{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- Independence, commutation and trace equivalence (stage S3).
--
-- Actions are deterministic functions on a state that is a product over
-- locations.  Each action declares one footprint: the locations it may
-- read or write.  Two actions are independent when their footprints are
-- disjoint.
--
--   ZZ-8   independent actions commute;
--   ZZ-13  trace-equivalent action lists reach the same state;
--   ZZ-14  so they give the same verdict on any invariant at the END;
--   ZZ-15  but NOT the same per-step verdicts: a counterexample
--          (module PerStepCounterexample);
--   ZZ-16  per-step verdicts ARE preserved when, in addition, no aspect
--          is touched by both swapped actions (strong independence).
--
-- The hypotheses on actions (writes-inside, reads-inside) are parameters:
-- whether a real system's declared footprints satisfy them is evidence to
-- supply, and a wrong declaration makes any reduction built on this
-- unsound.  Equality of states is pointwise; no function extensionality.
-- No postulates, no standard library.
module ZigzagTrace where

open import ZigzagScaffold

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A
infixr 5 _∷_

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

module Trace
  (Loc : Set) (Val : Loc → Set)
  (Aspect Event : Set)
  (fpA  : Aspect → Loc → Set)            -- footprint an aspect's invariant reads
  (fpE  : Event → Loc → Set)             -- footprint an action reads or writes
  (fpE? : (e : Event) (l : Loc) → fpE e l ⊎ (fpE e l → ⊥))
  where

  State : Set
  State = (l : Loc) → Val l

  infix 4 _≗_
  _≗_ : State → State → Set
  s ≗ s' = (l : Loc) → s l ≡ s' l

  -- Independence: disjoint footprints.  Dependence is its complement.
  Indep : Event → Event → Set
  Indep e e' = (l : Loc) → fpE e l → fpE e' l → ⊥

  -- An action misses an aspect when their footprints are disjoint.
  MissesA : Event → Aspect → Set
  MissesA e a = (l : Loc) → fpE e l → fpA a l → ⊥

  module Actions
    (act : Event → State → State)
    -- An action changes nothing outside its footprint.
    (writes-inside : (e : Event) (s : State) (l : Loc)
                   → (fpE e l → ⊥) → act e s l ≡ s l)
    -- What an action does inside its footprint depends only on the
    -- footprint.
    (reads-inside  : (e : Event) (s s' : State)
                   → ((l : Loc) → fpE e l → s l ≡ s' l)
                   → (l : Loc) → fpE e l → act e s l ≡ act e s' l)
    where

    act-resp : (e : Event) {s s' : State} → s ≗ s' → act e s ≗ act e s'
    act-resp e {s} {s'} p l with fpE? e l
    ... | inl f = reads-inside e s s' (λ m _ → p m) l f
    ... | inr n = trans (writes-inside e s l n)
                        (trans (p l) (sym (writes-inside e s' l n)))

    -- ZZ-8: independent actions commute.
    commute : (e e' : Event) → Indep e e' → (s : State)
            → act e' (act e s) ≗ act e (act e' s)
    commute e e' ind s l with fpE? e l | fpE? e' l
    ... | inl f | inl f' = ⊥-elim (ind l f f')
    ... | inl f | inr n' =
      trans (writes-inside e' (act e s) l n')
            (reads-inside e s (act e' s)
               (λ m fm → sym (writes-inside e' s m (λ fm' → ind m fm fm'))) l f)
    ... | inr n | inl f' =
      trans (reads-inside e' (act e s) s
               (λ m fm' → writes-inside e s m (λ fm → ind m fm fm')) l f')
            (sym (writes-inside e (act e' s) l n))
    ... | inr n | inr n' =
      trans (writes-inside e' (act e s) l n')
      (trans (writes-inside e s l n)
      (trans (sym (writes-inside e' s l n'))
             (sym (writes-inside e (act e' s) l n))))

    run : List Event → State → State
    run []       s = s
    run (e ∷ xs) s = run xs (act e s)

    run-resp : (xs : List Event) {s s' : State} → s ≗ s' → run xs s ≗ run xs s'
    run-resp []       p = p
    run-resp (e ∷ xs) p = run-resp xs (act-resp e p)

    -- Trace equivalence: swap adjacent independent actions, anywhere.
    infix 4 _≈T_
    data _≈T_ : List Event → List Event → Set where
      nil  : [] ≈T []
      cons : (e : Event) {xs ys : List Event} → xs ≈T ys → (e ∷ xs) ≈T (e ∷ ys)
      swap : {e e' : Event} (xs : List Event) → Indep e e'
           → (e ∷ e' ∷ xs) ≈T (e' ∷ e ∷ xs)
      tran : {xs ys zs : List Event} → xs ≈T ys → ys ≈T zs → xs ≈T zs

    -- ZZ-13: trace-equivalent lists reach the same state.
    run-≈T : {xs ys : List Event} → xs ≈T ys → {s s' : State} → s ≗ s'
           → run xs s ≗ run ys s'
    run-≈T nil        p = p
    run-≈T (cons e q) p = run-≈T q (act-resp e p)
    run-≈T (swap {e} {e'} xs ind) {s} {s'} p =
      run-resp xs (λ l → trans (commute e e' ind s l)
                               (act-resp e (act-resp e' p) l))
    run-≈T (tran q r) p = λ l → trans (run-≈T q p l) (run-≈T r (λ _ → refl) l)

    module Verdict
      (Inv : Aspect → State → Set)
      -- An invariant reads only its aspect's footprint.
      (inv-local : (a : Aspect) {s s' : State}
                 → ((l : Loc) → fpA a l → s l ≡ s' l) → Inv a s → Inv a s')
      where

      AllInv : State → Set
      AllInv s = (a : Aspect) → Inv a s

      -- ZZ-14: the verdict at the end of a run is the same across a
      -- trace class.
      end-verdict : (a : Aspect) {xs ys : List Event} → xs ≈T ys
                  → {s s' : State} → s ≗ s'
                  → Inv a (run xs s) → Inv a (run ys s')
      end-verdict a q p = inv-local a (λ l _ → run-≈T q p l)

      allinv-resp : {s s' : State} → s ≗ s' → AllInv s → AllInv s'
      allinv-resp p h a = inv-local a (λ l _ → p l) (h a)

      -- An action that misses an aspect preserves its invariant.
      frameE : (e : Event) (a : Aspect) {s : State}
             → MissesA e a → Inv a s → Inv a (act e s)
      frameE e a {s} m =
        inv-local a (λ l fa → sym (writes-inside e s l (λ fe → m l fe fa)))

      -- Per-step discipline: every invariant holds at every state
      -- along the run, the start included.
      Along : List Event → State → Set
      Along []       s = AllInv s
      Along (e ∷ xs) s = Σ (AllInv s) (λ _ → Along xs (act e s))

      along-head : (xs : List Event) {s : State} → Along xs s → AllInv s
      along-head []       h = h
      along-head (e ∷ xs) h = fst h

      along-resp : (xs : List Event) {s s' : State} → s ≗ s'
                 → Along xs s → Along xs s'
      along-resp []       p h = allinv-resp p h
      along-resp (e ∷ xs) p h =
        allinv-resp p (fst h) , along-resp xs (act-resp e p) (snd h)

      -- Strong independence: disjoint footprints, and no aspect is
      -- touched by both actions.
      IndepS : Event → Event → Set
      IndepS e e' =
        Σ (Indep e e') (λ _ → (a : Aspect) → MissesA e a ⊎ MissesA e' a)

      infix 4 _≈S_
      data _≈S_ : List Event → List Event → Set where
        nil  : [] ≈S []
        cons : (e : Event) {xs ys : List Event} → xs ≈S ys → (e ∷ xs) ≈S (e ∷ ys)
        swap : {e e' : Event} (xs : List Event) → IndepS e e'
             → (e ∷ e' ∷ xs) ≈S (e' ∷ e ∷ xs)
        tran : {xs ys zs : List Event} → xs ≈S ys → ys ≈S zs → xs ≈S zs

      -- The middle state of the swapped pair.
      swap-mid : (e e' : Event) → IndepS e e' → (s : State)
               → AllInv s → AllInv (act e' (act e s)) → AllInv (act e' s)
      swap-mid e e' (ind , str) s h0 h2 a with str a
      ... | inr me' = frameE e' a me' (h0 a)
      ... | inl me  = inv-local a agree (h2 a)
        where
        agree : (l : Loc) → fpA a l → act e' (act e s) l ≡ act e' s l
        agree l fa with fpE? e' l
        ... | inl f' = reads-inside e' (act e s) s
                         (λ m fm' → writes-inside e s m (λ fm → ind m fm fm')) l f'
        ... | inr n' = trans (writes-inside e' (act e s) l n')
                       (trans (writes-inside e s l (λ fe → me l fe fa))
                              (sym (writes-inside e' s l n')))

      -- ZZ-16: under strong independence the per-step discipline is
      -- the same across a trace class.
      along-≈S : {xs ys : List Event} → xs ≈S ys → {s s' : State} → s ≗ s'
               → Along xs s → Along ys s'
      along-≈S nil        p h = allinv-resp p h
      along-≈S (cons e q) p h =
        allinv-resp p (fst h) , along-≈S q (act-resp e p) (snd h)
      along-≈S (swap {e} {e'} xs is) {s} {s'} p h =
        along-resp (e' ∷ e ∷ xs) p
          ( fst h
          , ( swap-mid e e' is s (fst h) (along-head xs (snd (snd h)))
            , along-resp xs (commute e e' (fst is) s) (snd (snd h)) ) )
      along-≈S (tran q r) p h = along-≈S r (λ _ → refl) (along-≈S q p h)

----------------------------------------------------------------------
-- ZZ-15.  Plain independence does not preserve per-step verdicts.
--
-- Two locations x and y, both Boolean.  One aspect, whose invariant
-- reads both: "if x is set then y is set".  Action ex sets x; action ey
-- sets y.  Their footprints are disjoint, so they are independent, and
-- both orders end in the same state.  But from the all-false state,
-- ey-then-ex keeps the invariant at every step, and ex-then-ey breaks
-- it in the middle.  So a reduction that keeps one order per trace
-- class can miss a transient violation, unless independence also
-- requires that no aspect is touched by both actions (ZZ-16).
----------------------------------------------------------------------
module PerStepCounterexample where

  data L : Set where x y : L
  data E : Set where ex ey : E

  isX : L → Bool
  isX x = true
  isX y = false

  y≢x : y ≡ x → ⊥
  y≢x eq = false≢true (cong isX eq)

  x≢y : x ≡ y → ⊥
  x≢y eq = y≢x (sym eq)

  fpE : E → L → Set
  fpE ex l = l ≡ x
  fpE ey l = l ≡ y

  fpE? : (e : E) (l : L) → fpE e l ⊎ (fpE e l → ⊥)
  fpE? ex x = inl refl
  fpE? ex y = inr y≢x
  fpE? ey x = inr x≢y
  fpE? ey y = inl refl

  open Trace L (λ _ → Bool) ⊤ E (λ _ _ → ⊤) fpE fpE?

  act : E → State → State
  act ex s x = true
  act ex s y = s y
  act ey s x = s x
  act ey s y = true

  writes-inside : (e : E) (s : State) (l : L) → (fpE e l → ⊥) → act e s l ≡ s l
  writes-inside ex s x n = ⊥-elim (n refl)
  writes-inside ex s y n = refl
  writes-inside ey s x n = refl
  writes-inside ey s y n = ⊥-elim (n refl)

  reads-inside : (e : E) (s s' : State) → ((l : L) → fpE e l → s l ≡ s' l)
               → (l : L) → fpE e l → act e s l ≡ act e s' l
  reads-inside ex s s' p x f = refl
  reads-inside ex s s' p y f = ⊥-elim (y≢x f)
  reads-inside ey s s' p x f = ⊥-elim (x≢y f)
  reads-inside ey s s' p y f = refl

  open Actions act writes-inside reads-inside

  -- "If x is set then y is set."
  Inv : ⊤ → State → Set
  Inv _ s = s x ≡ true → s y ≡ true

  inv-local : (a : ⊤) {s s' : State}
            → ((l : L) → ⊤ → s l ≡ s' l) → Inv a s → Inv a s'
  inv-local a p h sx = trans (sym (p y tt)) (h (trans (p x tt) sx))

  open Verdict Inv inv-local

  s0 : State
  s0 _ = false

  -- The two actions are independent ...
  indep : Indep ex ey
  indep l fx fy = x≢y (trans (sym fx) fy)

  -- ... so the two orders are trace-equivalent ...
  same-class : (ex ∷ ey ∷ []) ≈T (ey ∷ ex ∷ [])
  same-class = swap [] indep

  -- ... and ey-then-ex keeps the invariant at every step ...
  good-order : Along (ey ∷ ex ∷ []) s0
  good-order = (λ _ → keep) , ((λ _ _ → refl) , (λ _ _ → refl))
    where
    keep : false ≡ true → false ≡ true
    keep p = p

  -- ... while ex-then-ey breaks it in the middle.
  bad-order : Along (ex ∷ ey ∷ []) s0 → ⊥
  bad-order h = false≢true (fst (snd h) tt refl)

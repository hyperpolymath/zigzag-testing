{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- What a route crosses, stated correctly.
--
-- `Crosses` in ZigzagScaffold was meant to say "some event touches a and
-- that or a later event touches b".  It does not: it is equivalent to
-- "one event touches both" and is symmetric (crosses⇔cotouch,
-- crosses-sym below).  This module keeps that fact on record and gives
-- the two relations that were conflated:
--
--   CoTouch r a b   one event on r touches both a and b (unordered);
--   Then r a b      an event touches a, and that or a later event
--                   touches b (ordered).
--
-- `Then` is strictly weaker than `CoTouch` and is not symmetric
-- (Separation below).  Neither is a semantic intersection: that is the
-- footprint overlap of ZigzagFrame.  No postulates, no standard library.
module ZigzagCrossing where

open import ZigzagScaffold

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

module Crossing
  (Aspect State Event : Set)
  (Step    : State → Event → State → Set)
  (Touched : Event → Aspect → Set)
  (Inv     : Aspect → State → Set)
  where

  open Model Aspect State Event Step Touched Inv

  -- Some event on the route touches the aspect.
  data TouchedOn : {s t : State} → Route s t → Aspect → Set where
    here  : {s s' t : State} {e : Event} {st : Step s e s'} {r : Route s' t}
            {a : Aspect} → Touched e a → TouchedOn (cons st r) a
    there : {s s' t : State} {e : Event} {st : Step s e s'} {r : Route s' t}
            {a : Aspect} → TouchedOn r a → TouchedOn (cons st r) a

  -- One event touches both aspects.
  data CoTouch : {s t : State} → Route s t → Aspect → Aspect → Set where
    here  : {s s' t : State} {e : Event} {st : Step s e s'} {r : Route s' t}
            {a b : Aspect} → Touched e a → Touched e b → CoTouch (cons st r) a b
    there : {s s' t : State} {e : Event} {st : Step s e s'} {r : Route s' t}
            {a b : Aspect} → CoTouch r a b → CoTouch (cons st r) a b

  -- Ordered crossing: an event touches a; that event or a later one touches b.
  data Then : {s t : State} → Route s t → Aspect → Aspect → Set where
    here  : {s s' t : State} {e : Event} {st : Step s e s'} {r : Route s' t}
            {a b : Aspect}
          → Touched e a → TouchedOn (cons st r) b → Then (cons st r) a b
    there : {s s' t : State} {e : Event} {st : Step s e s'} {r : Route s' t}
            {a b : Aspect} → Then r a b → Then (cons st r) a b

  -- The scaffold's relation is exactly CoTouch.
  crosses→cotouch : {s t : State} {r : Route s t} {a b : Aspect}
                  → Crosses r a b → CoTouch r a b
  crosses→cotouch (here ta tb) = here ta tb
  crosses→cotouch (later _ c)  = there (crosses→cotouch c)
  crosses→cotouch (skip c)     = there (crosses→cotouch c)

  cotouch→crosses : {s t : State} {r : Route s t} {a b : Aspect}
                  → CoTouch r a b → Crosses r a b
  cotouch→crosses (here ta tb) = here ta tb
  cotouch→crosses (there c)    = skip (cotouch→crosses c)

  -- ... and is therefore symmetric: it cannot tell (a,b) from (b,a).
  crosses-sym : {s t : State} {r : Route s t} {a b : Aspect}
              → Crosses r a b → Crosses r b a
  crosses-sym (here ta tb) = here tb ta
  crosses-sym (later _ c)  = skip (crosses-sym c)
  crosses-sym (skip c)     = skip (crosses-sym c)

  -- A co-touch is an ordered crossing, in both orders.
  cotouch→then : {s t : State} {r : Route s t} {a b : Aspect}
               → CoTouch r a b → Then r a b
  cotouch→then (here ta tb) = here ta (here tb)
  cotouch→then (there c)    = there (cotouch→then c)

  ------------------------------------------------------------------
  -- The same two relations computed by recursion on the route.  A
  -- concrete route can then be refuted by computation, without
  -- matching on an indexed route (unsupported under Cubical Agda).
  ------------------------------------------------------------------
  TouchedOnF : {s t : State} → Route s t → Aspect → Set
  TouchedOnF done               x = ⊥
  TouchedOnF (cons {e = e} _ r) x = Touched e x ⊎ TouchedOnF r x

  ThenF : {s t : State} → Route s t → Aspect → Aspect → Set
  ThenF done                x y = ⊥
  ThenF (cons {e = e} st r) x y =
    (Σ (Touched e x) (λ _ → TouchedOnF (cons {e = e} st r) y)) ⊎ ThenF r x y

  CoTouchF : {s t : State} → Route s t → Aspect → Aspect → Set
  CoTouchF done               x y = ⊥
  CoTouchF (cons {e = e} _ r) x y =
    (Σ (Touched e x) (λ _ → Touched e y)) ⊎ CoTouchF r x y

  touchedOn→F : {s t : State} {r : Route s t} {x : Aspect}
              → TouchedOn r x → TouchedOnF r x
  touchedOn→F (here t)  = inl t
  touchedOn→F (there p) = inr (touchedOn→F p)

  then→F : {s t : State} {r : Route s t} {x y : Aspect}
         → Then r x y → ThenF r x y
  then→F (here t p) = inl (t , touchedOn→F p)
  then→F (there p)  = inr (then→F p)

  cotouch→F : {s t : State} {r : Route s t} {x y : Aspect}
            → CoTouch r x y → CoTouchF r x y
  cotouch→F (here tx ty) = inl (tx , ty)
  cotouch→F (there p)    = inr (cotouch→F p)

-- Separation: a route with an ordered crossing a-then-b that has neither
-- the reverse crossing nor a co-touch.  So `Then` is not symmetric and is
-- not `CoTouch`.
module Separation where
  data Asp : Set where a b : Asp

  -- Distinctness by a Bool code, as for Grade in the scaffold.
  isA : Asp → Bool
  isA a = true
  isA b = false

  b≢a : b ≡ a → ⊥
  b≢a eq = false≢true (cong isA eq)

  a≢b : a ≡ b → ⊥
  a≢b eq = b≢a (sym eq)

  open Model Asp ⊤ Asp (λ _ _ _ → ⊤) (λ e x → e ≡ x) (λ _ _ → ⊤)
  open Crossing Asp ⊤ Asp (λ _ _ _ → ⊤) (λ e x → e ≡ x) (λ _ _ → ⊤)

  a-then-b : Route tt tt
  a-then-b = cons {s = tt} {s' = tt} {s'' = tt} {e = a} tt
               (cons {s = tt} {s' = tt} {s'' = tt} {e = b} tt (done {tt}))

  forward : Then a-then-b a b
  forward = here refl (there (here refl))

  no-reverseF : ThenF a-then-b b a → ⊥
  no-reverseF (inl (p , _))                 = a≢b p
  no-reverseF (inr (inl (_ , inl q)))       = b≢a q
  no-reverseF (inr (inl (_ , inr ())))
  no-reverseF (inr (inr ()))

  no-reverse : Then a-then-b b a → ⊥
  no-reverse p = no-reverseF (then→F p)

  no-cotouchF : CoTouchF a-then-b a b → ⊥
  no-cotouchF (inl (_ , q))       = a≢b q
  no-cotouchF (inr (inl (p , _))) = b≢a p
  no-cotouchF (inr (inr ()))

  no-cotouch : CoTouch a-then-b a b → ⊥
  no-cotouch p = no-cotouchF (cotouch→F p)

  -- Ordered-pair coverage can be complete with no co-touch at all.  The
  -- route a, b, a crosses a-then-b and b-then-a, so both ordered pairs
  -- count as covered, yet no event touches both aspects.  A fault that
  -- needs one event to touch both (or two dependent actions at once) is
  -- outside what ordered-pair coverage measures.
  a-b-a : Route tt tt
  a-b-a = cons {s = tt} {s' = tt} {s'' = tt} {e = a} tt
            (cons {s = tt} {s' = tt} {s'' = tt} {e = b} tt
              (cons {s = tt} {s' = tt} {s'' = tt} {e = a} tt (done {tt})))

  a-then-b′ : Then a-b-a a b
  a-then-b′ = here refl (there (here refl))

  b-then-a′ : Then a-b-a b a
  b-then-a′ = there (here refl (there (here refl)))

  then-both-ways-no-cotouchF : CoTouchF a-b-a a b → ⊥
  then-both-ways-no-cotouchF (inl (_ , q))             = a≢b q
  then-both-ways-no-cotouchF (inr (inl (p , _)))       = b≢a p
  then-both-ways-no-cotouchF (inr (inr (inl (_ , q)))) = a≢b q
  then-both-ways-no-cotouchF (inr (inr (inr ())))

  then-both-ways-no-cotouch : CoTouch a-b-a a b → ⊥
  then-both-ways-no-cotouch p = then-both-ways-no-cotouchF (cotouch→F p)

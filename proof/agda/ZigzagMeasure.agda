{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- Coverage of a suite, as the structure a measure is stated over.
--
-- A suite is a list of runs.  What a run "hits" is a parameter: a face
-- of the interaction complex, a transition, an ordered pair -- any of the
-- coverage notions compared under decision D3.  A suite covers a target
-- when some run in it hits the target.
--
-- ZZ-11: coverage turns suite concatenation into union (covers-++ and
-- its converse).  So coverage is monotone, and the order of the runs
-- does not matter.  Nothing here counts or weighs: the measure itself
-- (how likely a generator is to produce a hitting run) is evidence in a
-- receipt, not a theorem.  No postulates, no standard library.
module ZigzagMeasure where

open import ZigzagScaffold

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A
infixr 5 _∷_ _++_

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

module Coverage (Run Target : Set) (Hits : Run → Target → Set) where

  -- Some run in the suite hits the target.  Defined by recursion on the
  -- suite, so the lemmas below need no matching on an indexed family
  -- (unsupported under Cubical Agda).
  Covers : List Run → Target → Set
  Covers []       t = ⊥
  Covers (r ∷ rs) t = Hits r t ⊎ Covers rs t

  covers-left : (S : List Run) {T : List Run} {t : Target}
              → Covers S t → Covers (S ++ T) t
  covers-left []       ()
  covers-left (_ ∷ rs) (inl h) = inl h
  covers-left (_ ∷ rs) (inr c) = inr (covers-left rs c)

  covers-right : (S : List Run) {T : List Run} {t : Target}
               → Covers T t → Covers (S ++ T) t
  covers-right []       c = c
  covers-right (_ ∷ rs) c = inr (covers-right rs c)

  -- Union, one direction ...
  covers-++ : (S : List Run) {T : List Run} {t : Target}
            → Covers S t ⊎ Covers T t → Covers (S ++ T) t
  covers-++ S (inl c) = covers-left S c
  covers-++ S (inr c) = covers-right S c

  -- ... and the other: a concatenated suite covers nothing new.
  covers-split : (S : List Run) {T : List Run} {t : Target}
               → Covers (S ++ T) t → Covers S t ⊎ Covers T t
  covers-split []       c       = inr c
  covers-split (_ ∷ rs) (inl h) = inl (inl h)
  covers-split (_ ∷ rs) (inr c) with covers-split rs c
  ... | inl l = inl (inr l)
  ... | inr r = inr r

  -- Order does not matter.
  covers-swap : (S T : List Run) {t : Target}
              → Covers (S ++ T) t → Covers (T ++ S) t
  covers-swap S T c with covers-split S c
  ... | inl l = covers-right T l
  ... | inr r = covers-left T r

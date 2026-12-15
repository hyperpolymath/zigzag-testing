{-# OPTIONS --safe --without-K --cubical-compatible #-}
-- SPDX-License-Identifier: MPL-2.0
-- Zigzag frame lemma and ZZ-5 (touched-suffices).
--
-- State is a product over locations.  Each aspect declares the
-- footprint its invariant reads; each event declares the locations it
-- may write.  Under three hypotheses (H1-H3 below), asserting after
-- each step only the invariants of the aspects that step touches is as
-- strong as the full per-step discipline `Checked` of ZigzagScaffold.
--
-- No postulates, no standard library.  The hypotheses are parameters:
-- whether a real system satisfies them is evidence to supply (the
-- "frame audit"), not a theorem of this file.
module ZigzagFrame where

open import ZigzagScaffold

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

module Footprint
  (Loc : Set) (Val : Loc → Set)          -- state is a product over locations
  (Aspect Event : Set)
  (fp : Aspect → Loc → Set)              -- footprint an aspect's invariant reads
  (wr : Event → Loc → Set)               -- locations an event may write
  where

  State : Set
  State = (l : Loc) → Val l

  -- An event misses an aspect when its write set and the aspect's
  -- footprint share no location.
  Misses : Event → Aspect → Set
  Misses e a = (l : Loc) → wr e l → fp a l → ⊥

  module System
    (Step    : State → Event → State → Set)
    (Touched : Event → Aspect → Set)
    (Inv     : Aspect → State → Set)
    -- H1: an invariant reads only its footprint.
    (inv-local  : (a : Aspect) {s s' : State}
                → ((l : Loc) → fp a l → s l ≡ s' l) → Inv a s → Inv a s')
    -- H2: a step writes only its declared write set.
    -- Read `Step` as the causal effect of one command, not as a whole
    -- tick of the system.  A tick that also runs ambient dynamics writes
    -- nearly everything, so H2 then holds only for a write set too large
    -- to be useful (experiment E2: per-tick write sets did not separate
    -- IDApTIK's aspects; write sets measured against an idle twin did).
    (step-frame : {s s' : State} {e : Event} → Step s e s'
                → (l : Loc) → (wr e l → ⊥) → s l ≡ s' l)
    -- H3: `Touched` over-approximates overlap, decidably.
    (touched?   : (e : Event) (a : Aspect) → Touched e a ⊎ Misses e a)
    where

    open Model Aspect State Event Step Touched Inv

    -- Frame: a step that misses an aspect preserves its invariant.
    frame : {s s' : State} {e : Event} (a : Aspect)
          → Misses e a → Step s e s' → Inv a s → Inv a s'
    frame a dis st = inv-local a (λ l fl → step-frame st l (λ w → dis l w fl))

    -- Touched-only discipline: after each step, assert only the
    -- invariants of the aspects that step touches.
    data CheckedT : {s t : State} → Route s t → Set where
      done : {s : State} → CheckedT (done {s})
      cons : {s s' t : State} {e : Event} {st : Step s e s'} {r : Route s' t}
           → ((a : Aspect) → Touched e a → Inv a s')
           → CheckedT r → CheckedT (cons st r)

    step-all : {s s' : State} {e : Event} → Step s e s'
             → ((a : Aspect) → Touched e a → Inv a s')
             → AllInv s → AllInv s'
    step-all {e = e} st chk h a with touched? e a
    ... | inl t   = chk a t
    ... | inr dis = frame a dis st (h a)

    -- ZZ-5: from a state where every invariant holds, the touched-only
    -- discipline yields the full per-step discipline.
    touched-suffices : {s t : State} {r : Route s t}
                     → AllInv s → CheckedT r → Checked r
    touched-suffices h done = done h
    touched-suffices h (cons {st = st} chk c) =
      cons h (touched-suffices (step-all st chk h) c)

    -- ZZ-7 (violation locality): if a step breaks an aspect's invariant,
    -- the step touches that aspect.  This is the frame lemma read
    -- backwards, and it is what the frame audit tests: a broken
    -- invariant on an untouched aspect refutes H1, H2 or H3.
    violation-touches : {s s' : State} {e : Event} (a : Aspect)
                      → Step s e s' → Inv a s → (Inv a s' → ⊥)
                      → Touched e a
    violation-touches {e = e} a st h broken with touched? e a
    ... | inl t   = t
    ... | inr dis = ⊥-elim (broken (frame a dis st h))

-- SPDX-License-Identifier: MPL-2.0
-- Lean recheck leg for proof/agda/ZigzagFrame.agda (frame, ZZ-5).
-- Re-proved by hand.  Lean core only: no Mathlib, no dependencies.
-- Statement correspondence is recorded in proof/CORRESPONDENCE.adoc.

namespace ZigzagFrame

section Footprint

variable {Loc : Type} {Val : Loc → Type} {Aspect Event : Type}
variable (fp : Aspect → Loc → Prop) (wr : Event → Loc → Prop)

/-- An event misses an aspect when its write set and the aspect's
footprint share no location. -/
def Misses (e : Event) (a : Aspect) : Prop :=
  ∀ l : Loc, wr e l → fp a l → False

variable (Step : ((l : Loc) → Val l) → Event → ((l : Loc) → Val l) → Prop)
variable (Touched : Event → Aspect → Prop)
variable (Inv : Aspect → ((l : Loc) → Val l) → Prop)

def AllInv (s : (l : Loc) → Val l) : Prop := ∀ a, Inv a s

inductive Route : ((l : Loc) → Val l) → ((l : Loc) → Val l) → Type where
  | done : (s : (l : Loc) → Val l) → Route s s
  | cons : {s s' t : (l : Loc) → Val l} → {e : Event} →
      Step s e s' → Route s' t → Route s t

/-- The full per-step discipline (`Checked` in ZigzagScaffold.agda). -/
inductive Checked : {s t : (l : Loc) → Val l} → Route Step s t → Prop where
  | done : {s : (l : Loc) → Val l} → AllInv Inv s → Checked (Route.done s)
  | cons : {s s' t : (l : Loc) → Val l} → {e : Event} →
      {st : Step s e s'} → {r : Route Step s' t} →
      AllInv Inv s → Checked r → Checked (Route.cons st r)

/-- The touched-only discipline. -/
inductive CheckedT : {s t : (l : Loc) → Val l} → Route Step s t → Prop where
  | done : {s : (l : Loc) → Val l} → CheckedT (Route.done s)
  | cons : {s s' t : (l : Loc) → Val l} → {e : Event} →
      {st : Step s e s'} → {r : Route Step s' t} →
      (∀ a, Touched e a → Inv a s') → CheckedT r → CheckedT (Route.cons st r)

-- H1: an invariant reads only its footprint.
variable (inv_local : ∀ (a : Aspect) (s s' : (l : Loc) → Val l),
  (∀ l, fp a l → s l = s' l) → Inv a s → Inv a s')
-- H2: a step writes only its declared write set.
variable (step_frame : ∀ (s s' : (l : Loc) → Val l) (e : Event),
  Step s e s' → ∀ l, ¬ wr e l → s l = s' l)
-- H3: Touched over-approximates overlap, decidably.
variable (touched_dec : ∀ (e : Event) (a : Aspect),
  Touched e a ∨ Misses fp wr e a)

include inv_local step_frame in
theorem frame (s s' : (l : Loc) → Val l) (e : Event) (a : Aspect)
    (dis : Misses fp wr e a) (st : Step s e s') (h : Inv a s) : Inv a s' :=
  inv_local a s s' (fun l fl => step_frame s s' e st l (fun w => dis l w fl)) h

include inv_local step_frame touched_dec in
theorem step_all (s s' : (l : Loc) → Val l) (e : Event) (st : Step s e s')
    (chk : ∀ a, Touched e a → Inv a s') (h : AllInv Inv s) : AllInv Inv s' :=
  fun a => match touched_dec e a with
    | Or.inl t => chk a t
    | Or.inr dis => frame fp wr Step Inv inv_local step_frame s s' e a dis st (h a)

include inv_local step_frame touched_dec in
/-- ZZ-5. -/
theorem touched_suffices {s t : (l : Loc) → Val l} (r : Route Step s t)
    (h : AllInv Inv s) (c : CheckedT Step Touched Inv r) : Checked Step Inv r := by
  induction c with
  | done => exact Checked.done h
  | cons chk _ ih =>
    exact Checked.cons h
      (ih (step_all fp wr Step Touched Inv inv_local step_frame touched_dec _ _ _ ‹_› chk h))

include inv_local step_frame touched_dec in
/-- ZZ-7: a step that breaks an invariant touches its aspect. -/
theorem violation_touches (s s' : (l : Loc) → Val l) (e : Event) (a : Aspect)
    (st : Step s e s') (h : Inv a s) (broken : ¬ Inv a s') : Touched e a :=
  match touched_dec e a with
  | Or.inl t => t
  | Or.inr dis => absurd (frame fp wr Step Inv inv_local step_frame s s' e a dis st h) broken

end Footprint

end ZigzagFrame

#print axioms ZigzagFrame.frame
#print axioms ZigzagFrame.touched_suffices
#print axioms ZigzagFrame.violation_touches

(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq recheck leg for proof/agda/ZigzagFrame.agda (frame, ZZ-5).
   Re-proved by hand.  No axioms, no library beyond the prelude.
   Statement correspondence is recorded in proof/CORRESPONDENCE.adoc. *)

Section Footprint.

  Variable Loc : Type.
  Variable Val : Loc -> Type.
  Variables Aspect Event : Type.
  Variable fp : Aspect -> Loc -> Prop.
  Variable wr : Event -> Loc -> Prop.

  Definition State : Type := forall l : Loc, Val l.

  Definition Misses (e : Event) (a : Aspect) : Prop :=
    forall l : Loc, wr e l -> fp a l -> False.

  Variable Step : State -> Event -> State -> Prop.
  Variable Touched : Event -> Aspect -> Prop.
  Variable Inv : Aspect -> State -> Prop.

  (* H1: an invariant reads only its footprint. *)
  Hypothesis inv_local : forall (a : Aspect) (s s' : State),
      (forall l, fp a l -> s l = s' l) -> Inv a s -> Inv a s'.
  (* H2: a step writes only its declared write set. *)
  Hypothesis step_frame : forall (s s' : State) (e : Event),
      Step s e s' -> forall l, ~ wr e l -> s l = s' l.
  (* H3: Touched over-approximates overlap, decidably. *)
  Hypothesis touched_dec : forall (e : Event) (a : Aspect),
      Touched e a \/ Misses e a.

  Definition AllInv (s : State) : Prop := forall a, Inv a s.

  Inductive Route : State -> State -> Type :=
  | rdone : forall s, Route s s
  | rcons : forall s s' t e, Step s e s' -> Route s' t -> Route s t.

  (* The full per-step discipline (Checked in ZigzagScaffold.agda). *)
  Inductive Checked : forall s t, Route s t -> Prop :=
  | cdone : forall s, AllInv s -> Checked s s (rdone s)
  | ccons : forall s s' t e (st : Step s e s') (r : Route s' t),
      AllInv s -> Checked s' t r -> Checked s t (rcons s s' t e st r).

  (* The touched-only discipline. *)
  Inductive CheckedT : forall s t, Route s t -> Prop :=
  | tdone : forall s, CheckedT s s (rdone s)
  | tcons : forall s s' t e (st : Step s e s') (r : Route s' t),
      (forall a, Touched e a -> Inv a s') ->
      CheckedT s' t r -> CheckedT s t (rcons s s' t e st r).

  Theorem frame : forall (s s' : State) (e : Event) (a : Aspect),
      Misses e a -> Step s e s' -> Inv a s -> Inv a s'.
  Proof.
    intros s s' e a dis st h.
    apply (inv_local a s s'); [| exact h].
    intros l fl. apply (step_frame s s' e st).
    intro w. exact (dis l w fl).
  Qed.

  Lemma step_all : forall (s s' : State) (e : Event),
      Step s e s' -> (forall a, Touched e a -> Inv a s') ->
      AllInv s -> AllInv s'.
  Proof.
    intros s s' e st chk h a.
    destruct (touched_dec e a) as [t | dis].
    - exact (chk a t).
    - exact (frame s s' e a dis st (h a)).
  Qed.

  (* ZZ-5. *)
  Theorem touched_suffices : forall s t (r : Route s t),
      AllInv s -> CheckedT s t r -> Checked s t r.
  Proof.
    intros s t r h c. induction c as [s | s s' t e st r chk c IH].
    - apply cdone. exact h.
    - apply ccons; [exact h |].
      apply IH. exact (step_all s s' e st chk h).
  Qed.

  (* ZZ-7: a step that breaks an invariant touches its aspect. *)
  Theorem violation_touches : forall (s s' : State) (e : Event) (a : Aspect),
      Step s e s' -> Inv a s -> ~ Inv a s' -> Touched e a.
  Proof.
    intros s s' e a st h broken.
    destruct (touched_dec e a) as [t | dis].
    - exact t.
    - exfalso. apply broken. exact (frame s s' e a dis st h).
  Qed.

End Footprint.

Print Assumptions frame.
Print Assumptions touched_suffices.
Print Assumptions violation_touches.

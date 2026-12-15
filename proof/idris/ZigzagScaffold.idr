-- Zigzag testing proof scaffold, Idris 2 port.
-- STATUS: type-checks under Idris 2 0.8.0 (`idris2 --check`), total, with
-- no unsafe escape.  It is an engineering artefact (the
-- API shape): Idris 2 is off the Proof Witness Grade ladder.  The Agda
-- files (ZigzagScaffold.agda, ZigzagFrame.agda) are the proofs of record.
module ZigzagScaffold

%default total

-- A zigzag system: aspect inventory, states, events, model step
-- relation, aspects touched per event, invariant owned per aspect.
-- Correspondence with a real executor is an assumption to evidence,
-- not a theorem of this scaffold.
parameters (Aspect, State, Event : Type)
           (Step : State -> Event -> State -> Type)
           (Touched : Event -> Aspect -> Type)
           (Inv : Aspect -> State -> Type)

  public export
  AllInv : State -> Type
  AllInv s = (a : Aspect) -> Inv a s

  public export
  data Route : State -> State -> Type where
    Done : {s : State} -> Route s s
    Cons : {s, s', t : State} -> {e : Event}
        -> Step s e s' -> Route s' t -> Route s t

  ||| Per-step assertion discipline (paper S4.2).
  public export
  data Checked : {s, t : State} -> Route s t -> Type where
    CheckedDone : {s : State} -> AllInv s -> Checked (Done {s})
    CheckedCons : {s, s', t : State} -> {e : Event}
               -> {st : Step s e s'} -> {r : Route s' t}
               -> AllInv s -> Checked r -> Checked (Cons st r)

  export
  soundEnd : {s, t : State} -> {r : Route s t} -> Checked r -> AllInv t
  soundEnd (CheckedDone h)   = h
  soundEnd (CheckedCons _ c) = soundEnd c

  export
  soundStart : {s, t : State} -> {r : Route s t} -> Checked r -> AllInv s
  soundStart (CheckedDone h)   = h
  soundStart (CheckedCons h _) = h

  ||| Intersection relation, as in the Agda scaffold.  The December 2026
  ||| assessment shows it is equivalent to "one event touches both
  ||| aspects"; it is kept unchanged here pending owner decision D3.
  public export
  data Crosses : {s, t : State} -> Route s t -> Aspect -> Aspect -> Type where
    Here  : {s, s', t : State} -> {e : Event}
         -> {st : Step s e s'} -> {r : Route s' t} -> {a, b : Aspect}
         -> Touched e a -> Touched e b -> Crosses (Cons st r) a b
    Later : {s, s', t : State} -> {e : Event}
         -> {st : Step s e s'} -> {r : Route s' t} -> {a, b : Aspect}
         -> Touched e a -> Crosses r a b -> Crosses (Cons st r) a b
    Skip  : {s, s', t : State} -> {e : Event}
         -> {st : Step s e s'} -> {r : Route s' t} -> {a, b : Aspect}
         -> Crosses r a b -> Crosses (Cons st r) a b

  public export
  record NegControl (a : Aspect) where
    constructor MkNegControl
    broken   : State
    violates : Inv a broken -> Void

||| Receipt evidence fields (paper S6.2).  Grade is derived by
||| function, never supplied by the tested repository (S6.3).
public export
record Receipt where
  constructor MkReceipt
  revisionsPinned   : Bool
  inventoryDeclared : Bool
  seedReplayable    : Bool
  coverageStated    : Bool
  faultsDeclared    : Bool
  negControlsCaught : Bool
  correspondence    : Bool
  ondBoundaryStated : Bool
  unknownsNamed     : Bool

public export
data Grade = GradeA | GradePartial | GradeNone

public export
allEvidence : Receipt -> Bool
allEvidence r =
  r.revisionsPinned && r.inventoryDeclared && r.seedReplayable &&
  r.coverageStated && r.faultsDeclared && r.negControlsCaught &&
  r.correspondence && r.ondBoundaryStated && r.unknownsNamed

public export
gradeOf : Bool -> Grade
gradeOf True  = GradeA
gradeOf False = GradePartial

public export
deriveGrade : Receipt -> Grade
deriveGrade r = gradeOf (allEvidence r)

||| Explicit code distinguishing GradeA, mirroring the Agda proof
||| route (no constructor-injectivity / indexed-match reliance).
public export
gradeCode : Grade -> Bool
gradeCode GradeA       = True
gradeCode GradePartial = False
gradeCode GradeNone    = False

export
gradeOfASound : (b : Bool) -> gradeOf b = GradeA -> b = True
gradeOfASound True  _  = Refl
gradeOfASound False eq = absurd (cong gradeCode eq)

||| The top grade is unreachable unless every evidence field holds.
export
gradeASound : (r : Receipt) -> deriveGrade r = GradeA -> allEvidence r = True
gradeASound r eq = gradeOfASound (allEvidence r) eq

||| OND: observable trace constant over the secret (paper S6.4).
public export
Noninterfering : (secret, obs : Type) -> (observe : secret -> obs) -> Type
Noninterfering secret obs observe = (x, y : secret) -> observe x = observe y

export
residueSafe : {0 secret, obs, residue : Type} -> {0 observe : secret -> obs}
           -> Noninterfering secret obs observe -> (f : obs -> residue)
           -> (x, y : secret) -> f (observe x) = f (observe y)
residueSafe ni f x y = cong f (ni x y)

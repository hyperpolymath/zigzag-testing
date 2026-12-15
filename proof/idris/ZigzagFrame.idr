-- Footprint declaration API and the frame lemma, Idris 2.
-- Mirrors proof/agda/ZigzagFrame.agda.  Engineering artefact: the proof
-- of record is the Agda file with its Rocq and Lean recheck legs.
module ZigzagFrame

%default total

||| State as a product over locations.
public export
FState : (loc : Type) -> (val : loc -> Type) -> Type
FState loc val = (l : loc) -> val l

||| An event misses an aspect when its write set and the aspect's
||| footprint share no location.
public export
Misses : {loc : Type} -> (fp : aspect -> loc -> Type) -> (wr : event -> loc -> Type)
      -> event -> aspect -> Type
Misses fp wr e a = (l : loc) -> wr e l -> fp a l -> Void

-- What a system declares to use the touched-only discipline:
--   Loc, Val   the state, as a product over locations
--   fp         the footprint an aspect's invariant reads
--   wr         the locations an event may write
--   H1-H3      the three hypotheses the frame audit tests
parameters (Loc : Type) (Val : Loc -> Type)
           (Aspect, Event : Type)
           (fp : Aspect -> Loc -> Type)
           (wr : Event -> Loc -> Type)
           (Step : FState Loc Val -> Event -> FState Loc Val -> Type)
           (Touched : Event -> Aspect -> Type)
           (Inv : Aspect -> FState Loc Val -> Type)
           -- H1: an invariant reads only its footprint.
           (invLocal : (a : Aspect) -> (s, s' : FState Loc Val)
                    -> ((l : Loc) -> fp a l -> s l = s' l)
                    -> Inv a s -> Inv a s')
           -- H2: a step writes only its declared write set.
           (stepFrame : (s, s' : FState Loc Val) -> (e : Event) -> Step s e s'
                     -> (l : Loc) -> (wr e l -> Void) -> s l = s' l)
           -- H3: Touched over-approximates overlap, decidably.
           (touchedDec : (e : Event) -> (a : Aspect)
                      -> Either (Touched e a) (Misses fp wr e a))

  ||| Frame: a step that misses an aspect preserves its invariant.
  export
  frame : (s, s' : FState Loc Val) -> (e : Event) -> (a : Aspect)
       -> Misses fp wr e a -> Step s e s' -> Inv a s -> Inv a s'
  frame s s' e a dis st =
    invLocal a s s' (\l, fl => stepFrame s s' e st l (\w => dis l w fl))

  ||| One touched-only check extends "every invariant holds" across a step.
  export
  stepAll : (s, s' : FState Loc Val) -> (e : Event) -> Step s e s'
         -> ((a : Aspect) -> Touched e a -> Inv a s')
         -> ((a : Aspect) -> Inv a s) -> (a : Aspect) -> Inv a s'
  stepAll s s' e st chk h a = case touchedDec e a of
    Left t    => chk a t
    Right dis => frame s s' e a dis st (h a)

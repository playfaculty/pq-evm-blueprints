import Traversal

namespace WhirProofOrder

variable {D : Type*} [Inhabited D]

/-- Convert the complete level-order section, rejecting a mismatched declared size. -/
def reorderWire (s : Shape) (wire : List D) : Option (List D) :=
  if (levelHelpers s).length = wire.length then
    some ((helpers s).map (assign (levelHelpers s) wire))
  else none

/-- The level-order section assigns digests to missing nodes in bottom-up, left-to-right order. -/
def readLevel (H : D → D → D) (s : Shape) (leaf : Path → D) (wire : List D) : Option D :=
  if (levelHelpers s).length = wire.length then some (root H s leaf (assign (levelHelpers s) wire))
  else none

/-- Parse exactly one DFS section, requiring all supplied digests to be consumed. -/
def readDfs (H : D → D → D) (s : Shape) (leaf : Path → D) (wire : List D) : Option D := do
  let (r, tail) ← consume H s leaf wire
  if tail.isEmpty then some r else none

/-- Conversion followed by the complete DFS decoder reproduces the original decoder's
optional root on every supplied message, for arbitrary compression and leaf values. -/
theorem convert_then_read (H : D → D → D) (s : Shape) (leaf : Path → D) (wire : List D) :
    (reorderWire s wire).bind (readDfs H s leaf) = readLevel H s leaf wire := by
  by_cases valid : (levelHelpers s).length = wire.length
  · have run := consume_helpers H s leaf (assign (levelHelpers s) wire) []
    simp only [List.append_nil] at run
    simp [reorderWire,readLevel,valid,readDfs,run]
  · simp [reorderWire,readLevel,valid]

/-- The executable conversion assigns the same bytes to the same positions in both formats. -/
theorem reorderWire_sound (s : Shape) (wire out : List D) (eqn : reorderWire s wire = some out) :
    Reorders s wire out := by
  unfold reorderWire at eqn
  split at eqn
  next n =>
    obtain rfl := Option.some.inj eqn
    refine ⟨assign (levelHelpers s) wire,?_,rfl⟩
    exact assign_map _ _ ((order_perm s).nodup_iff.mpr (helpers_nodup s)) n
  next => contradiction

end WhirProofOrder

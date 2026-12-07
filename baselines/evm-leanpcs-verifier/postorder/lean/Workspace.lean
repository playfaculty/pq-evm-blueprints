import Traversal

namespace WhirProofOrder

/-- Sum the active internal nodes from the two sides at each common depth. -/
def addRows : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::addRows as bs

private theorem sum_addRows (a b : List ℕ) : (addRows a b).sum = a.sum + b.sum := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons a as ih => cases b <;> simp [addRows,ih]; omega

/-- Joining two subtrees preserves the greater row height. -/
theorem len_addRows (a b : List ℕ) : (addRows a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRows]
  | cons a as ih => cases b <;> simp [addRows,ih]

/-- Occupied internal-node counts in each row from the root to the leaves. -/
def activeRows : Shape → List ℕ
  | .leaf => []
  | .left a | .right a => 1 :: activeRows a
  | .fork a b => 1 :: addRows (activeRows a) (activeRows b)

/-- A query trie at public depth d has d internal rows. -/
theorem activeRows_build (d base : ℕ) (xs : List ℕ) : (activeRows (build d base xs)).length = d := by
  induction d generalizing base xs with
  | zero => rfl
  | succ d ih =>
    simp only [build]
    split
    · simp [activeRows,ih]
    · split <;> simp [activeRows,ih,len_addRows]

/-- Number of opened leaves, hence hashes supplied in the active input array. -/
def openings : Shape → ℕ
  | .leaf => 1
  | .left a | .right a => openings a
  | .fork a b => openings a + openings b

/-- The row verifier switches to a register for the single path above the first fork. -/
def branchingTree : Shape → Shape
  | .left a | .right a => branchingTree a
  | s => s

/-- One sentinel plus two word stores per active parent on every non-singleton pass. -/
def bulkRowStores : List ℕ → ℕ
  | [] => 0
  | n::ns => 1+2*n+bulkRowStores ns

private theorem bulk_cost (rows : List ℕ) :
    bulkRowStores rows = rows.length + 2*rows.sum := by
  induction rows with
  | nil => rfl
  | cons n ns ih => simp [bulkRowStores,ih]; omega

/-- V7 writes its active arrays from the leaves to the first shared root. -/
def levelStores (s : Shape) : ℕ := bulkRowStores (activeRows (branchingTree s)).reverse

/-- The DFS stores one sentinel, then one height and one digest for every nonfinal query. -/
def pendingStores (s : Shape) : ℕ := 1+2*(openings s-1)

private theorem positive_openings (s : Shape) : 0 < openings s := by
  induction s with
  | leaf => decide
  | left a ih | right a ih => exact ih
  | fork a b ih _ => exact Nat.add_pos_left ih _

private theorem internal_count (s : Shape) :
    (activeRows s).sum + 1 = (helpers s).length + openings s := by
  induction s with
  | leaf => rfl
  | left a ih | right a ih => simp [activeRows,helpers,openings]; omega
  | fork a b ih jh => simp [activeRows,helpers,openings,sum_addRows]; omega

/-- Exact comparison of writes to traversal workspace, excluding the shared hash scratch.
The extra depth term accounts for V7's register-only unary tail above the first shared root. -/
theorem workspace_store_identity (s : Shape) :
    levelStores s + 1 + 2*(activeRows s).length =
      pendingStores s + 2*(helpers s).length + 3*(activeRows (branchingTree s)).length := by
  induction s with
  | leaf => rfl
  | left a ih | right a ih =>
    simp [levelStores,pendingStores,branchingTree,activeRows,helpers,openings] at ih ⊢
    omega
  | fork a b =>
    have count := internal_count (.fork a b)
    have pos := positive_openings (.fork a b)
    simp only [levelStores,pendingStores,branchingTree,bulk_cost,List.length_reverse,List.sum_reverse]
    omega

end WhirProofOrder

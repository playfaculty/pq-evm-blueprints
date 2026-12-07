import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Basic

namespace WhirProofOrder

/-- The tree induced by the queried leaves. A unary node has one supplied sibling. -/
inductive Shape where
  | leaf
  | left (child : Shape)
  | right (child : Shape)
  | fork (left right : Shape)
  deriving DecidableEq, Repr

/-- Root-relative binary paths, in left-to-right order at a fixed depth. -/
abbrev Path := List Bool

/-- Missing subtree roots in the order consumed by the depth-first verifier.
The sibling of a unary node comes after the entire queried child. -/
def helpers : Shape → List Path
  | .leaf => []
  | .left a => (helpers a).map (false :: ·) ++ [[true]]
  | .right a => (helpers a).map (true :: ·) ++ [[false]]
  | .fork a b => (helpers a).map (false :: ·) ++ (helpers b).map (true :: ·)

/-- Join the helper rows from the two queried children, left child first at every depth. -/
def mergeRows {α : Type*} : List (List α) → List (List α) → List (List α)
  | [], b => b
  | a, [] => a
  | x::xs, y::ys => (x++y) :: mergeRows xs ys

private theorem mergeRows_flatten {α : Type*} (a b : List (List α)) :
    (mergeRows a b).flatten.Perm (a.flatten ++ b.flatten) := by
  induction a generalizing b with
  | nil => simp [mergeRows]
  | cons x xs ih =>
    cases b with
    | nil => simp [mergeRows]
    | cons y ys =>
      simp only [mergeRows,List.flatten_cons,List.append_assoc]
      exact (((ih ys).append_left y).append_left x).trans
        ((List.perm_append_comm_assoc y xs.flatten ys.flatten).append_left x)

/-- All missing sibling positions at each depth, traversing each level left to right. -/
def rows : Shape → List (List Path)
  | .leaf => []
  | .left a => [[true]] :: (rows a).map (List.map (false :: ·))
  | .right a => [[false]] :: (rows a).map (List.map (true :: ·))
  | .fork a b => [] :: mergeRows ((rows a).map (List.map (false :: ·)))
      ((rows b).map (List.map (true :: ·)))

private theorem rows_flatten (s : Shape) : (rows s).flatten.Perm (helpers s) := by
  induction s with
  | leaf => simp [rows,helpers]
  | left a ih =>
    simp only [rows,helpers,List.flatten_cons,List.singleton_append,←List.map_flatten]
    exact ((ih.map (false :: ·)).cons [true]).trans (List.perm_append_singleton _ _).symm
  | right a ih =>
    simp only [rows,helpers,List.flatten_cons,List.singleton_append,←List.map_flatten]
    exact ((ih.map (true :: ·)).cons [false]).trans (List.perm_append_singleton _ _).symm
  | fork a b ih jh =>
    simp only [rows,helpers,List.flatten_cons,List.nil_append]
    refine (mergeRows_flatten _ _).trans ?_
    simpa only [←List.map_flatten] using (ih.map (false :: ·)).append (jh.map (true :: ·))

/-- The level-order verifier reads complete rows from the leaves toward the root. -/
def levelHelpers (s : Shape) : List Path := (rows s).reverse.flatten

/-- Either wire traversal names exactly the same helper paths, counting multiplicity. -/
theorem order_perm (s : Shape) : (levelHelpers s).Perm (helpers s) :=
  (List.reverse_perm (rows s)).flatten.trans (rows_flatten s)

variable {D : Type*}

/-- Hash the queried subtrees using the missing subtree roots at their actual positions. -/
def root (H : D → D → D) : Shape → (Path → D) → (Path → D) → D
  | .leaf, leaf, _ => leaf []
  | .left a, leaf, value =>
    H (root H a (fun p => leaf (false::p)) (fun p => value (false::p))) (value [true])
  | .right a, leaf, value =>
    H (value [false]) (root H a (fun p => leaf (true::p)) (fun p => value (true::p)))
  | .fork a b, leaf, value =>
    H (root H a (fun p => leaf (false::p)) (fun p => value (false::p)))
      (root H b (fun p => leaf (true::p)) (fun p => value (true::p)))

/-- Parse one induced tree, returning its root and the unused suffix of the proof. -/
def consume (H : D → D → D) : Shape → (Path → D) → List D → Option (D × List D)
  | .leaf, leaf, xs => some (leaf [],xs)
  | .left a, leaf, xs => do
    let (v,ys) ← consume H a (fun p => leaf (false::p)) xs
    match ys with
    | [] => none
    | h::tail => some (H v h,tail)
  | .right a, leaf, xs => do
    let (v,ys) ← consume H a (fun p => leaf (true::p)) xs
    match ys with
    | [] => none
    | h::tail => some (H h v,tail)
  | .fork a b, leaf, xs => do
    let (v,ys) ← consume H a (fun p => leaf (false::p)) xs
    let (w,zs) ← consume H b (fun p => leaf (true::p)) ys
    return (H v w,zs)

/-- Exact root and byte-block boundary for arbitrary noncommutative compression and arbitrary digests. -/
theorem consume_helpers (H : D → D → D) (s : Shape) (leaf value : Path → D) (tail : List D) :
    consume H s leaf ((helpers s).map value ++ tail) = some (root H s leaf value,tail) := by
  induction s generalizing leaf value tail with
  | leaf => rfl
  | left a ih => simp [helpers,root,consume,List.map_map,Function.comp_def,List.append_assoc,ih]
  | right a ih => simp [helpers,root,consume,List.map_map,Function.comp_def,List.append_assoc,ih]
  | fork a b ih jh => simp [helpers,root,consume,List.map_map,Function.comp_def,List.append_assoc,ih,jh]

theorem helpers_nonempty_path (s : Shape) : [] ∉ helpers s := by
  cases s <;> simp [helpers]

theorem helpers_nodup (s : Shape) : (helpers s).Nodup := by
  have tag (p : Bool) : Function.Injective (fun x : Path => p::x) := by intro a b h; simpa using h
  induction s with
  | leaf => simp [helpers]
  | left a ih =>
    rw [helpers,List.nodup_append]
    exact ⟨ih.map (tag false), by simp, by simp⟩
  | right a ih =>
    rw [helpers,List.nodup_append]
    exact ⟨ih.map (tag true), by simp, by simp⟩
  | fork a b ih jh =>
    rw [helpers,List.nodup_append]
    exact ⟨ih.map (tag false), jh.map (tag true), by simp⟩


/-- Associate the supplied digests with their positions. Only queried helper positions are read. -/
def assign [Inhabited D] : List Path → List D → Path → D
  | k::ks, x::xs, p => if p=k then x else assign ks xs p
  | _, _, _ => default

/-- Reading all distinct positions after assignment recovers the original wire. -/
theorem assign_map [Inhabited D] (ks : List Path) (xs : List D) (h : ks.Nodup) (n : ks.length = xs.length) :
    ks.map (assign ks xs) = xs := by
  induction ks generalizing xs with
  | nil => cases xs <;> simp_all
  | cons k ks ih =>
    cases xs with
    | nil => simp at n
    | cons x xs =>
      obtain ⟨hk,nd⟩ := List.nodup_cons.mp h
      have tail := ih xs nd (by simpa using n)
      simp only [List.map_cons,assign,ite_true,List.cons.injEq,true_and]
      refine Eq.trans ?_ tail
      apply List.map_congr_left
      intro i hi
      have : i≠k := fun e => hk (e ▸ hi)
      simp [this]

private theorem supply [Inhabited D] (ks : List Path) (xs : List D) (h : ks.Nodup)
    (lengths : ks.length = xs.length) : ∃ f : Path → D, ks.map f = xs :=
  ⟨assign ks xs,assign_map ks xs h lengths⟩

/-- The two wires agree on the digest assigned to each missing subtree. -/
def Reorders (s : Shape) (level dfs : List D) : Prop :=
  ∃ value : Path → D, (levelHelpers s).map value = level ∧ (helpers s).map value = dfs

private theorem reorder_unique [Inhabited D] {ks js : List Path} (perm : ks.Perm js) (hn : ks.Nodup)
    (wire : List D) (h : ks.length = wire.length) :
    ∃! out, ∃ f : Path → D, ks.map f = wire ∧ js.map f = out := by
  obtain ⟨f,hf⟩ := supply _ _ hn h
  refine ⟨js.map f, ⟨f,hf,rfl⟩, ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact List.map_congr_left (fun i hi => List.map_inj_left.mp (hg.trans hf.symm) i (perm.mem_iff.mpr hi))

/-- Every exact-length level stream has one DFS image, including streams with repeated byte values. -/
theorem unique_dfs [Inhabited D] (s : Shape) (wire : List D) (lengths : (levelHelpers s).length = wire.length) :
    ∃! out, Reorders s wire out :=
  reorder_unique (order_perm s) ((order_perm s).nodup_iff.mpr (helpers_nodup s)) wire lengths

/-- Reordering is invertible even when several supplied digests are equal. -/
theorem unique_level [Inhabited D] (s : Shape) (wire : List D) (lengths : (helpers s).length = wire.length) :
    ∃! input, Reorders s input wire := by
  simpa only [Reorders,and_comm] using
    reorder_unique (order_perm s).symm (helpers_nodup s) wire lengths

/-- The supported query interface requires at least one distinct in-range index in ascending order. -/
def Valid (depth : ℕ) (query : List ℕ) :=
  query ≠ [] ∧ query.Pairwise (· < ·) ∧ ∀ i ∈ query, i < 2^depth

/-- Build the trie induced by the sorted Fiat–Shamir query positions inside an interval.
The caller requires a nonempty query. Recursive calls only visit nonempty children. -/
def build : ℕ → ℕ → List ℕ → Shape
  | 0,_,_ => .leaf
  | d+1,base,xs =>
    let mid := base+2^d
    let l := xs.filter (· < mid)
    let r := xs.filter (mid ≤ ·)
    if l.isEmpty then .right (build d mid r)
    else if r.isEmpty then .left (build d base l)
    else .fork (build d base l) (build d mid r)

/-- Reject unsupported indices before either traversal interprets any sibling digest. -/
def prepare (depth : ℕ) (xs : List ℕ) : Option Shape :=
  if xs ≠ [] ∧ xs.Pairwise (· < ·) ∧ xs.all (· < 2^depth) then some (build depth 0 xs) else none

/-- Duplicate, unordered and out-of-range lists fail the interface guard. -/
theorem prepare_accepts (d : ℕ) (xs : List ℕ) : (prepare d xs).isSome ↔ Valid d xs := by
  simp [prepare,Valid,List.all_eq_true]

/-- Recover actual leaf indices from the induced shape, starting at an interval origin. -/
def positions : ℕ → ℕ → Shape → Finset ℕ
  | 0,base,_ => {base}
  | _+1,_,.leaf => ∅
  | d+1,base,.left t => positions d base t
  | d+1,base,.right t => positions d (base+2^d) t
  | d+1,base,.fork l r => positions d base l ∪ positions d (base+2^d) r

/-- Building the occupied trie retains exactly the requested nonempty interval subset. -/
theorem build_positions (d base : ℕ) (xs : List ℕ) (hne : xs ≠ [])
    (bounds : ∀ i ∈ xs, base ≤ i ∧ i < base+2^d) :
    positions d base (build d base xs) = xs.toFinset := by
  induction d generalizing base xs with
  | zero =>
    ext i
    simp only [positions,Finset.mem_singleton,List.mem_toFinset]
    constructor
    · intro h
      subst i
      obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil xs hne
      have := bounds k hk
      have : k=base := by simpa using Nat.eq_of_le_of_lt_succ this.1 (by simpa using this.2)
      simpa [this] using hk
    · intro hi
      obtain ⟨lo,up⟩ := bounds i hi
      simp only [Nat.pow_zero] at up
      omega
  | succ d ih =>
    let m := base+2^d
    let l := xs.filter (· < m)
    let r := xs.filter (m ≤ ·)
    have hl (i) : i ∈ l ↔ i ∈ xs ∧ i<m := by simp [l]
    have hr (i) : i ∈ r ↔ i ∈ xs ∧ m ≤ i := by simp [r]
    have union : l.toFinset ∪ r.toFinset = xs.toFinset := by
      ext i
      simp only [Finset.mem_union,List.mem_toFinset,hl,hr]
      by_cases h : i<m <;> simp_all
    have L (ne : l≠[]) := ih base l ne (by
      intro i hi; obtain ⟨hx,lt⟩ := (hl i).mp hi; exact ⟨(bounds i hx).1,lt⟩)
    have R (ne : r≠[]) := ih m r ne (by
      intro i hi; obtain ⟨hx,le⟩ := (hr i).mp hi
      refine ⟨le,?_⟩
      have := (bounds i hx).2
      dsimp [m]
      rw [Nat.pow_succ] at this
      omega)
    change positions (d+1) base
      (if l.isEmpty then .right (build d m r) else if r.isEmpty then .left (build d base l)
       else .fork (build d base l) (build d m r)) = _
    by_cases el : l=[]
    · have er : r≠[] := by
        intro e
        have := List.exists_mem_of_ne_nil xs hne
        obtain ⟨i,hi⟩ := this
        by_cases h : i<m
        · simpa [el] using (hl i).mpr ⟨hi,h⟩
        · simpa [e] using (hr i).mpr ⟨hi,by omega⟩
      simpa [el,positions,R er,m] using union
    · by_cases er : r=[]
      · simpa [el,er,positions,L el,m] using union
      · simpa [el,er,positions,L el,R er,m] using union

/-- Any supported query list has a unique sibling permutation, consumes precisely its encoded
blocks and produces the same arbitrary hash root as evaluating those positioned helpers. -/
theorem verifier_equivalence [Inhabited D] (depth : ℕ) (indices : List ℕ) (t : Shape)
    (ready : prepare depth indices = some t) (wire : List D) (lengths : (levelHelpers t).length = wire.length)
    (H : D → D → D) (leaf : Path → D) :
    positions depth 0 t = indices.toFinset ∧
    ∃! out, Reorders t wire out ∧
      ∀ f : Path → D, (levelHelpers t).map f = wire → ∀ rest,
        consume H t leaf (out++rest) = some (root H t leaf f,rest) := by
  have good : Valid depth indices := (prepare_accepts depth indices).mp (by rw [ready]; rfl)
  have eq : t = build depth 0 indices := by
    unfold prepare at ready
    split at ready <;> simp_all
  refine ⟨eq ▸ build_positions depth 0 indices good.1 (by
    intro i hi; exact ⟨Nat.zero_le _, by simpa using good.2.2 i hi⟩),?_⟩
  obtain ⟨out,ho,huniq⟩ := unique_dfs t wire lengths
  refine ⟨out,⟨ho,?_⟩,fun z hz => huniq z hz.1⟩
  rintro f hf rest
  have := huniq ((helpers t).map f) ⟨f,hf,rfl⟩
  rw [←this]
  exact consume_helpers H t leaf f rest

end WhirProofOrder

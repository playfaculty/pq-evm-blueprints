import Init

namespace B_d23c9b2adc2fe7f5e27c746c9555421adc71b436794827d002fdb561df867054
namespace Contribution

def emptyZeros {H : Type} (h : H → H → H) : Nat → H → H
  | 0, z => z
  | i + 1, z => emptyZeros h i (h z z)

def treeRoot {H : Type} (h : H → H → H) : Nat → (Nat → H) → H
  | 0, leaves => leaves 0
  | d + 1, leaves => treeRoot h d (fun k => h (leaves (2 * k)) (leaves (2 * k + 1)))

def insertLeaf {H : Type} (h : H → H → H) :
    Nat → H → Nat → H → (Nat → H) → H × (Nat → H)
  | 0, _, _, cur, filled => (cur, filled)
  | d + 1, z, idx, cur, filled =>
      if idx % 2 = 0 then
        let r := insertLeaf h d (h z z) (idx / 2) (h cur z) (fun i => filled (i + 1))
        (r.1, fun i => if i = 0 then cur else r.2 (i - 1))
      else
        let r := insertLeaf h d (h z z) (idx / 2) (h (filled 0) cur) (fun i => filled (i + 1))
        (r.1, fun i => if i = 0 then filled 0 else r.2 (i - 1))

def MerkleInv {H : Type} (h : H → H → H) :
    Nat → (Nat → H) → Nat → (Nat → H) → Prop
  | 0, _, _, _ => True
  | d + 1, filled, idx, leaves =>
      (idx % 2 = 1 → filled 0 = leaves (idx - 1)) ∧
      MerkleInv h d (fun i => filled (i + 1)) (idx / 2) (fun k => h (leaves (2 * k)) (leaves (2 * k + 1)))

private theorem init_merkle_inv {H : Type} (h : H → H → H) :
    ∀ (d : Nat) (z0 : H),
      MerkleInv h d (fun i => emptyZeros h i z0) 0 (fun _ => z0)
  | 0, _ => trivial
  | d + 1, z0 => ⟨fun h0 => by simp at h0, init_merkle_inv h d (h z0 z0)⟩

private theorem insertLeaf_keeps_odd {H : Type} (h : H → H → H) :
    ∀ (d : Nat) (z : H) (idx : Nat) (cur : H) (filled : Nat → H) (i : Nat),
      i < d → (idx / 2 ^ i) % 2 = 1 → (insertLeaf h d z idx cur filled).2 i = filled i
  | 0, _, _, _, _, _, hi, _ => by omega
  | d + 1, z, idx, cur, filled, 0, _, hodd => by
      simp only [Nat.pow_zero, Nat.div_one] at hodd
      simp [insertLeaf, hodd]
  | d + 1, z, idx, cur, filled, i + 1, hi, hodd => by
      have hi' : i < d := by omega
      have hdiv : idx / 2 ^ (i + 1) = (idx / 2) / 2 ^ i := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hdiv] at hodd
      have ih := insertLeaf_keeps_odd h d (h z z) (idx / 2)
      simp only [insertLeaf]
      split
      · simpa using ih (h cur z) (fun j => filled (j + 1)) i hi' hodd
      · simpa using ih (h (filled 0) cur) (fun j => filled (j + 1)) i hi' hodd

private theorem merkleInv_congr {H : Type} (h : H → H → H) :
    ∀ (d : Nat) (idx : Nat) (f1 f2 l1 l2 : Nat → H),
      (∀ k, k < idx → l1 k = l2 k) →
      (∀ i, i < d → (idx / 2 ^ i) % 2 = 1 → f1 i = f2 i) →
      MerkleInv h d f1 idx l1 → MerkleInv h d f2 idx l2
  | 0, _, _, _, _, _, _, _, _ => trivial
  | d + 1, idx, f1, f2, l1, l2, hl, hf, hM => by
      rcases hM with ⟨hHead, hTail⟩
      refine ⟨?_, ?_⟩
      · intro hodd
        have hf0 := hf 0 (Nat.zero_lt_succ d) (by simpa using hodd)
        have hl0 := hl (idx - 1) (by omega)
        rw [← hf0, ← hl0]
        exact hHead hodd
      · apply merkleInv_congr h d (idx / 2) (fun i => f1 (i + 1)) (fun i => f2 (i + 1))
          (fun k => h (l1 (2 * k)) (l1 (2 * k + 1))) (fun k => h (l2 (2 * k)) (l2 (2 * k + 1)))
        · intro k hk
          rw [hl (2 * k) (by omega), hl (2 * k + 1) (by omega)]
        · intro i hi hodd
          have hdiv : idx / 2 ^ (i + 1) = (idx / 2) / 2 ^ i := by
            rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
          exact hf (i + 1) (by omega) (hdiv ▸ hodd)
        · exact hTail

private theorem pair_putEven {H : Type} (h : H → H → H)
    {leaves : Nat → H} {idx : Nat} {z leaf : H}
    (heven : idx % 2 = 0) (hz : ∀ k, idx < k → leaves k = z) :
    (fun k => h ((fun j => if j = idx then leaf else leaves j) (2 * k))
                ((fun j => if j = idx then leaf else leaves j) (2 * k + 1))) =
      (fun k => if k = idx / 2 then h leaf z else h (leaves (2 * k)) (leaves (2 * k + 1))) := by
  funext k
  by_cases hk : k = idx / 2
  · subst hk
    have e1 : 2 * (idx / 2) = idx := by omega
    simp [e1, hz (idx + 1) (by omega)]
  · have n1 : 2 * k ≠ idx := by omega
    have n2 : 2 * k + 1 ≠ idx := by omega
    simp [hk, n1, n2]

private theorem pair_putOdd {H : Type} (h : H → H → H)
    {leaves : Nat → H} {idx : Nat} {leaf prev : H}
    (hodd : idx % 2 = 1) (hprev : prev = leaves (idx - 1)) :
    (fun k => h ((fun j => if j = idx then leaf else leaves j) (2 * k))
                ((fun j => if j = idx then leaf else leaves j) (2 * k + 1))) =
      (fun k => if k = idx / 2 then h prev leaf else h (leaves (2 * k)) (leaves (2 * k + 1))) := by
  funext k
  by_cases hk : k = idx / 2
  · subst hk
    have e1 : 2 * (idx / 2) = idx - 1 := by omega
    have hSub : idx - 1 + 1 = idx := by omega
    have hne : idx - 1 ≠ idx := by omega
    simp [e1, hSub, hne, hprev]
  · have n1 : 2 * k ≠ idx := by omega
    have n2 : 2 * k + 1 ≠ idx := by omega
    simp [hk, n1, n2]

private theorem insertLeaf_correct {H : Type} (h : H → H → H) :
    ∀ (d : Nat) (z : H) (idx : Nat) (leaf : H) (filled leaves : Nat → H),
      idx < 2 ^ d →
      (∀ k, idx < k → leaves k = z) →
      MerkleInv h d filled idx leaves →
      (insertLeaf h d z idx leaf filled).1 = treeRoot h d (fun k => if k = idx then leaf else leaves k) ∧
      MerkleInv h d (insertLeaf h d z idx leaf filled).2 (idx + 1) (fun k => if k = idx then leaf else leaves k) ∧
      (∀ k, idx + 1 < k → (fun j => if j = idx then leaf else leaves j) k = z)
  | 0, z, idx, leaf, filled, leaves, hlt, hz, _ => by
      have h0 : idx = 0 := by simp at hlt; omega
      subst h0
      refine ⟨by simp [insertLeaf, treeRoot], trivial, fun k hk => ?_⟩
      have hkne : k ≠ 0 := by omega
      simp [hkne, hz k (by omega)]
  | d + 1, z, idx, leaf, filled, leaves, hlt, hz, hM => by
      have hlt' : idx / 2 < 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm] at hlt; omega
      rcases hM with ⟨hHead, hTail⟩
      have hPutZ : ∀ k, idx + 1 < k → (fun j => if j = idx then leaf else leaves j) k = z := by
        intro k hk
        have hne : k ≠ idx := by omega
        simp [hne, hz k (by omega)]
      have hzPair : ∀ k, idx / 2 < k → h (leaves (2 * k)) (leaves (2 * k + 1)) = h z z := by
        intro k hk
        rw [hz (2 * k) (by omega), hz (2 * k + 1) (by omega)]
      by_cases heven : idx % 2 = 0
      · have ih := insertLeaf_correct h d (h z z) (idx / 2) (h leaf z)
          (fun i => filled (i + 1)) (fun k => h (leaves (2 * k)) (leaves (2 * k + 1))) hlt' hzPair hTail
        have hEqRoot := pair_putEven h heven hz (leaf := leaf)
        refine ⟨?_, ?_, hPutZ⟩
        · simp only [insertLeaf, heven, ↓reduceIte, treeRoot]
          rw [hEqRoot]
          exact ih.1
        · simp only [insertLeaf, heven, ↓reduceIte, MerkleInv]
          have hDiv1 : (idx + 1) / 2 = idx / 2 := by omega
          refine ⟨fun _ => by simp, ?_⟩
          rw [hDiv1]
          apply merkleInv_congr h d (idx / 2) (fun i => filled (i + 1))
            (fun i => if i + 1 = 0 then leaf else (insertLeaf h d (h z z) (idx / 2) (h leaf z) (fun j => filled (j + 1))).2 i)
            (fun k => h (leaves (2 * k)) (leaves (2 * k + 1)))
            (fun k => h ((fun j => if j = idx then leaf else leaves j) (2 * k))
                        ((fun j => if j = idx then leaf else leaves j) (2 * k + 1)))
          · intro k hk
            have n1 : 2 * k ≠ idx := by omega
            have n2 : 2 * k + 1 ≠ idx := by omega
            simp [n1, n2]
          · intro i hi hodd
            simp [(insertLeaf_keeps_odd h d (h z z) (idx / 2) (h leaf z) (fun j => filled (j + 1)) i hi hodd).symm]
          · exact hTail
      · have hodd : idx % 2 = 1 := by omega
        have hprev : filled 0 = leaves (idx - 1) := hHead hodd
        have ih := insertLeaf_correct h d (h z z) (idx / 2) (h (filled 0) leaf)
          (fun i => filled (i + 1)) (fun k => h (leaves (2 * k)) (leaves (2 * k + 1))) hlt' hzPair hTail
        have hEqRoot := pair_putOdd h hodd hprev (leaf := leaf)
        refine ⟨?_, ?_, hPutZ⟩
        · simp only [insertLeaf, heven, ↓reduceIte, treeRoot]
          rw [hEqRoot]
          exact ih.1
        · simp only [insertLeaf, heven, ↓reduceIte, MerkleInv]
          have hDiv0 : (idx + 1) / 2 = idx / 2 + 1 := by omega
          refine ⟨fun hContra => by omega, ?_⟩
          rw [hDiv0, hEqRoot]
          simpa using ih.2.1

structure PoolState where
  leafIdx : Nat
  epoch : Nat
  curRoot : Nat
  bal : Nat
  dep : Nat
  fees : Nat
  roots : Nat → Nat
  nfs : Nat → Bool

def initPool (r0 : Nat) : PoolState :=
  ⟨0, 1, r0, 0, 0, 0, fun r => if r = r0 then 1 else 0, fun _ => false⟩

inductive Step : PoolState → Bool → Nat → Nat → PoolState → Prop where
  | deposit (s : PoolState) (v nr : Nat) :
      0 < v → s.leafIdx < 1048576 →
      Step s false 0 0
        ⟨s.leafIdx + 1, s.epoch + 1, nr, s.bal + v, s.dep + v, s.fees,
         fun r => if r = nr then s.epoch + 1 else s.roots r, s.nfs⟩
  | spend (s : PoolState) (rt nf0 nf1 nr fee ep : Nat) :
      s.roots rt ≠ 0 → s.roots rt = ep → nf0 ≠ nf1 →
      s.nfs nf0 = false → s.nfs nf1 = false →
      fee ≤ s.bal → s.leafIdx + 1 < 1048576 →
      Step s true nf0 nf1
        ⟨s.leafIdx + 2, s.epoch + 1, nr, s.bal - fee, s.dep, s.fees + fee,
         fun r => if r = nr then s.epoch + 1 else s.roots r,
         fun x => if x = nf0 ∨ x = nf1 then true else s.nfs x⟩

inductive Trace : PoolState → Nat → PoolState → Prop where
  | nil (s : PoolState) : Trace s 0 s
  | cons {s1 s2 s3 : PoolState} {isSp : Bool} {a b k : Nat} :
      Step s1 isSp a b s2 → Trace s2 k s3 → Trace s1 (k + 1) s3

def PoolInv (s : PoolState) : Prop :=
  s.bal + s.fees = s.dep ∧ s.leafIdx ≤ 1048576 ∧ 1 ≤ s.epoch ∧
  s.roots s.curRoot = s.epoch ∧ (∀ r, s.roots r ≤ s.epoch)

private theorem initPool_inv (r0 : Nat) : PoolInv (initPool r0) := by
  refine ⟨rfl, by simp [initPool], by simp [initPool], ?_, ?_⟩
  · simp [initPool]
  · intro r; simp only [initPool]; split <;> simp

private theorem step_inv {s1 s2 : PoolState} {sp : Bool} {a b : Nat}
    (hI : PoolInv s1) (hS : Step s1 sp a b s2) : PoolInv s2 := by
  rcases hI with ⟨hB, hL, hE, _, hH⟩
  cases hS with
  | deposit v nr _ hCap =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · simp
      · intro r; dsimp only; split
        · exact Nat.le_refl _
        · have := hH r; omega
  | spend rt nf0 nf1 nr fee ep _ _ _ _ _ hF hCap =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · simp
      · intro r; dsimp only; split
        · exact Nat.le_refl _
        · have := hH r; omega

private theorem trace_inv {s1 s2 : PoolState} {k : Nat}
    (hI : PoolInv s1) (hT : Trace s1 k s2) : PoolInv s2 := by
  induction hT with
  | nil => exact hI
  | cons hS _ ih => exact ih (step_inv hI hS)

private theorem step_nf_mono {s1 s2 : PoolState} {sp : Bool} {a b x : Nat}
    (hS : Step s1 sp a b s2) (hx : s1.nfs x = true) : s2.nfs x = true := by
  cases hS with
  | deposit => exact hx
  | spend =>
      dsimp only
      split
      · rfl
      · exact hx

private theorem trace_nf_mono {s1 s2 : PoolState} {k x : Nat}
    (hT : Trace s1 k s2) (hx : s1.nfs x = true) : s2.nfs x = true := by
  induction hT with
  | nil => exact hx
  | cons hS _ ih => exact ih (step_nf_mono hS hx)

private theorem spend_facts {s s' : PoolState} {nf0 nf1 : Nat}
    (hS : Step s true nf0 nf1 s') :
    nf0 ≠ nf1 ∧ s.nfs nf0 = false ∧ s.nfs nf1 = false ∧ s'.nfs nf0 = true ∧ s'.nfs nf1 = true := by
  cases hS
  exact ⟨by assumption, by assumption, by assumption, by simp, by simp⟩

theorem result :
    (∀ r0 k s, Trace (initPool r0) k s → PoolInv s) ∧
    (∀ s1 s1' s2 s2' k nf0 nf1 mf0 mf1,
      Step s1 true nf0 nf1 s1' →
      Trace s1' k s2 →
      Step s2 true mf0 mf1 s2' →
      nf0 ≠ nf1 ∧ mf0 ≠ mf1 ∧
      mf0 ≠ nf0 ∧ mf0 ≠ nf1 ∧ mf1 ≠ nf0 ∧ mf1 ≠ nf1) ∧
    (∀ {H : Type} (h : H → H → H) (d : Nat) (z : H),
      MerkleInv h d (fun i => emptyZeros h i z) 0 (fun _ => z) ∧
      ∀ (idx : Nat) (leaf : H) (filled leaves : Nat → H),
        idx < 2 ^ d →
        (∀ k, idx < k → leaves k = z) →
        MerkleInv h d filled idx leaves →
        (insertLeaf h d z idx leaf filled).1 = treeRoot h d (fun k => if k = idx then leaf else leaves k) ∧
        MerkleInv h d (insertLeaf h d z idx leaf filled).2 (idx + 1) (fun k => if k = idx then leaf else leaves k) ∧
        (∀ k, idx + 1 < k → (fun j => if j = idx then leaf else leaves j) k = z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r0 k s hT; exact trace_inv (initPool_inv r0) hT
  · intro s1 s1' s2 s2' k nf0 nf1 mf0 mf1 hS1 hT hS2
    obtain ⟨hne1, _, _, hs1n0, hs1n1⟩ := spend_facts hS1
    obtain ⟨hne2, hm0, hm1, _, _⟩ := spend_facts hS2
    have hs2n0 := trace_nf_mono hT hs1n0
    have hs2n1 := trace_nf_mono hT hs1n1
    have h00 : mf0 ≠ nf0 := fun h => by subst h; rw [hm0] at hs2n0; exact Bool.noConfusion hs2n0
    have h01 : mf0 ≠ nf1 := fun h => by subst h; rw [hm0] at hs2n1; exact Bool.noConfusion hs2n1
    have h10 : mf1 ≠ nf0 := fun h => by subst h; rw [hm1] at hs2n0; exact Bool.noConfusion hs2n0
    have h11 : mf1 ≠ nf1 := fun h => by subst h; rw [hm1] at hs2n1; exact Bool.noConfusion hs2n1
    exact ⟨hne1, hne2, h00, h01, h10, h11⟩
  · intro H h d z
    exact ⟨init_merkle_inv h d z, fun idx leaf filled leaves hlt hz hM =>
      insertLeaf_correct h d z idx leaf filled leaves hlt hz hM⟩

end Contribution

end B_d23c9b2adc2fe7f5e27c746c9555421adc71b436794827d002fdb561df867054

namespace B_1acc017e7a4762a19da2c84696f771b656551aa1caccd90a5f09e4589af20b61
open B_d23c9b2adc2fe7f5e27c746c9555421adc71b436794827d002fdb561df867054.Contribution

namespace PoolCarry
variable {A : Type} (H : A → A → A)

/-- Maintain the completed branch registers and return the new root. Higher
registers keep their previous values once the low binary carry has stopped. -/
def update : Nat → A → Nat → A → Bool → (Nat → A) → A × (Nat → A)
  | 0, _, _, v, _, p => (v,p)
  | d+1, z, n, v, c, p =>
    let left := n%2=0
    let u := if left then H v z else H (p 0) v
    let tail := update d (H z z) (n/2) u (c && decide (¬left)) (fun i => p (i+1))
    (tail.1, fun i => if i=0 then (if c && decide left then v else p 0) else tail.2 (i-1))

/-- Reconstruct every exposed filled-subtree register from the completed branch
registers and a partially filled lower subtree. The public getter starts at none. -/
def observe : Nat → A → Nat → Option A → (Nat → A) → Nat → A
  | 0, _, _, _, p => p
  | d+1, z, n, x, p =>
    let left := n%2=0
    let y := if left then x.map (fun t => H t z) else some (H (p 0) (x.getD z))
    fun i => if i=0 then (if left then x.getD (p 0) else p 0)
      else observe d (H z z) (n/2) y (fun j => p (j+1)) (i-1)

private theorem step (d : Nat) (z : A) (n : Nat) (v : A) (x : Option A) (c : Bool) (p : Nat → A) :
    insertLeaf H d z n v (observe H d z n x p) =
      let r := update H d z n v c p
      (r.1,observe H d z (n+c.toNat) (if c then none else some v) r.2) := by
  induction d generalizing z n v x c p with
  | zero => rfl
  | succ d ih =>
    by_cases bit : n%2=0
    · have odd : ¬(n+1)%2=0 := by omega
      have half : (n+1)/2=n/2 := by omega
      have tail := ih (H z z) (n/2) (H v z) (x.map (fun t => H t z)) false (fun i => p (i+1))
      cases c <;> simp [insertLeaf,update,observe,bit,odd,half,tail]
    · have even : (n+1)%2=0 := by omega
      have half : (n+1)/2=n/2+1 := by omega
      have tail := ih (H z z) (n/2) (H (p 0) v) (some (H (p 0) (x.getD z))) c (fun i => p (i+1))
      cases c <;> simp [insertLeaf,update,observe,bit,even,half,tail]

/-- The credited eager insertion computes exactly the same root and all the
same public register values after a successful append using carry storage. -/
theorem exact (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat → A) :
    insertLeaf H d z n v (observe H d z n none p) =
      let r := update H d z n v true p
      (r.1,observe H d z (n+1) none r.2) := step H d z n v none true p

/-- Recover the root of the lower prefix by traversing at most i branch registers. -/
def prefixRoot : Nat → A → Nat → A → (Nat → A) → A
  | 0,_,_,h,_ => h
  | i+1,z,n,h,p => prefixRoot i (H z z) (n/2)
      (if n%2=0 then H h z else H (p 0) h) (fun k => p (k+1))

private theorem closed_observe (i d : Nat) (hi : i<d) (z : A) (n : Nat) (x : Option A) (p : Nat→A) :
    observe H d z n x p i =
      if n/2^i%2=0 ∧ (x.isSome ∨ n%2^i≠0) then prefixRoot H i z n (x.getD z) p else p i := by
  induction i generalizing d z n x p with
  | zero =>
    cases d with
    | zero => contradiction
    | succ d => cases x <;> simp [observe,prefixRoot,Nat.mod_one]
  | succ i ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      have lt : i<d := by omega
      have mod : n%2^(i+1)=n%2+2*(n/2%2^i) := by rw [Nat.pow_succ',Nat.mod_mul]
      have div : n/2^(i+1)=n/2/2^i := by rw [Nat.pow_succ',Nat.div_div_eq_div_mul]
      by_cases bit : n%2=0
      · have double (t : Nat) : (2*t=0) ↔ t=0 := by omega
        cases x <;> simp [observe,bit,ih d lt,mod,div,prefixRoot,double]
      · cases x <;> simp [observe,bit,ih d lt,mod,div,prefixRoot]

/-- The public fixed-array getter needs the lower prefix exactly at an incomplete
left block. All other indices return the persistent register, including stale indices. -/
def getter (z : A) (n : Nat) (p : Nat → A) (i : Nat) : A :=
  if n/2^i%2=0 ∧ n%2^i≠0 then prefixRoot H i z n z p else p i

theorem getter_eq (i d : Nat) (hi : i<d) (z : A) (n : Nat) (p : Nat → A) :
    getter H z n p i=observe H d z n none p i := by
  simpa only [getter,Option.isSome_none,Bool.false_eq_true,false_or,Option.getD_none] using
    (closed_observe H i d hi z n none p).symm

/-- On an intermediate append, stop at the first newly completed left subtree.
The second append in a spend computes the sole new root exposed by the pool. -/
def storeOnly : Nat → Nat → A → (Nat → A) → Nat → A
  | 0,_,_,p => p
  | d+1,n,v,p =>
    if n%2=0 then fun i => if i=0 then v else p i
    else fun i => if i=0 then p 0 else storeOnly d (n/2) (H (p 0) v) (fun j => p (j+1)) (i-1)

private theorem stopped (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat → A) :
    (update H d z n v false p).2=p := by
  induction d generalizing z n v p with
  | zero => rfl
  | succ d ih =>
    funext i
    cases i <;> simp [update,ih]

/-- Deferring root construction affects no persistent register. -/
theorem store_eq (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat → A) :
    storeOnly H d n v p=(update H d z n v true p).2 := by
  induction d generalizing z n v p with
  | zero => rfl
  | succ d ih =>
    funext i
    by_cases bit : n%2=0
    · cases i <;> simp [storeOnly,update,bit,stopped]
    · cases i <;> simp [storeOnly,update,bit,ih (z:=H z z)]

/-- Number of physical branch-store operations executed by a carry append. -/
def stores : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,n => if n%2=0 then 1 else stores d (n/2)

/-- The final append fills the entire tree. All earlier appends store exactly once. -/
theorem stores_eq (d n : Nat) (room : n<2^d) :
    stores d n=if n+1=2^d then 0 else 1 := by
  induction d generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at room ⊢
    have eq : n=0 := by omega
    subst n
    rfl
  | succ d ih =>
    rw [Nat.pow_succ] at room ⊢
    by_cases bit : n%2=0
    · have less : n+1≠2^d*2 := by omega
      simp [stores,bit,less]
    · have eq : n/2+1=2^d ↔ n+1=2^d*2 := by omega
      simp [stores,bit,ih (n/2) (by omega),eq]

/-- Defer the root of every intermediate append, then materialize the last root. -/
def batch (d : Nat) (z : A) (last : A) : List A → Nat → (Nat → A) → A × (Nat → A)
  | [],n,p => update H d z n last true p
  | a::xs,n,p => batch d z last xs (n+1) (storeOnly H d n a p)

/-- The reference contract performs an eager full-depth insertion at each step. -/
def eagerBatch (d : Nat) (z : A) (last : A) : List A → Nat → (Nat → A) → A × (Nat → A)
  | [],n,p => insertLeaf H d z n last p
  | a::xs,n,p => eagerBatch d z last xs (n+1) (insertLeaf H d z n a p).2

/-- Overwrite the specified consecutive leaves in the abstract full tree. -/
def overlay (last : A) : List A → Nat → (Nat→A) → Nat→A
  | [],n,l => fun i => if i=n then last else l i
  | a::xs,n,l => overlay last xs (n+1) (fun i => if i=n then a else l i)

private theorem batch_eq (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat → A) :
    eagerBatch H d z last xs n (observe H d z n none p) =
      let r := batch H d z last xs n p
      (r.1,observe H d z (n+xs.length+1) none r.2) := by
  induction xs generalizing n p with
  | nil => exact exact H d z n last p
  | cons a xs ih =>
    have eq : n+(a::xs).length+1=n+1+xs.length+1 := by simp; omega
    simpa only [eagerBatch,batch,eq,exact,←store_eq] using ih (n+1) (storeOnly H d n a p)

/-- Single-step full-root and invariant law supplied by the reference insertion proof. -/
def InsertionLaw (d : Nat) (z : A) : Prop :=
  ∀ (n : Nat) (a : A) (p l : Nat → A), n<2^d → (∀ k,n<k → l k=z) → MerkleInv H d p n l →
    let l' := fun i => if i=n then a else l i
    (insertLeaf H d z n a p).1 = treeRoot H d l' ∧
    MerkleInv H d (insertLeaf H d z n a p).2 (n+1) l' ∧ (∀ k,n+1<k → l' k=z)

private theorem full (d : Nat) (z last : A) (xs : List A) (n : Nat) (p l : Nat → A)
    (granted : InsertionLaw H d z) (room : n+xs.length<2^d) (empty : ∀ k, n<k → l k=z)
    (ok : MerkleInv H d (observe H d z n none p) n l) :
    (batch H d z last xs n p).1=treeRoot H d (overlay last xs n l) := by
  induction xs generalizing n p l with
  | nil =>
    have first := granted n last (observe H d z n none p) l room empty ok
    simpa only [overlay,batch,exact] using first.1
  | cons a xs ih =>
    have used := granted n a (observe H d z n none p) l (by simp at room; omega) empty ok
    refine ih (n+1) (storeOnly H d n a p) (fun i => if i=n then a else l i) (by simp at room; omega) used.2.2 ?_
    simpa only [exact,←store_eq] using used.2.1

/-- Logical branch-store count for a nonempty batch starting at the given index. -/
def batchStores (d : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,n => stores d n + batchStores d m (n+1)

private theorem batchStores_eq (d m n : Nat) (room : n+m≤2^d) (pos : 0<m) :
    batchStores d m n=m-(if n+m=2^d then 1 else 0) := by
  induction m generalizing n with
  | zero => contradiction
  | succ m ih =>
    by_cases last : m=0
    · subst m
      rw [batchStores,batchStores,stores_eq d n (by omega)]
      split <;> omega
    · have before : n+1≠2^d := by omega
      have add : n+1+m=n+(m+1) := by omega
      rw [batchStores,stores_eq d n (by omega),ite_eq_right before,ih _ (by omega) (by omega),add]
      split <;> omega

/-- Any nonempty batch has the same full-tree root as explicit replacement of
its leaves, and the same public cache as eager insertion, at every in-range index.
A deposit consists of one insertion and a two-output spend consists of two. -/
theorem batch_spec (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat → A)
    (granted : InsertionLaw H d z) (room : n+xs.length<2^d) :
    let r := batch H d z last xs n p
    let e := eagerBatch H d z last xs n (observe H d z n none p)
    let stop := n+xs.length+1
    (∀ l, (∀ k,n<k → l k=z) → MerkleInv H d (observe H d z n none p) n l →
      r.1=treeRoot H d (overlay last xs n l)) ∧
    r.1=e.1 ∧ (∀ i<d, getter H z stop r.2 i=e.2 i) ∧
    batchStores d (xs.length+1) n = xs.length+1 - (if stop=2^d then 1 else 0) := by
  refine ⟨fun l hz hi => full H d z last xs n p l granted room hz hi,?_,?_,?_⟩
  · rw [batch_eq]
  · intro i hi
    rw [batch_eq]
    exact getter_eq H i d hi z _ _
  · have count := batchStores_eq d (xs.length+1) n (by omega) (by omega)
    simpa only [Nat.add_assoc] using count

private theorem prefix_eq (i : Nat) (z : A) (n : Nat) (v : A) (p : Nat → A) :
    prefixRoot H i z n v p=(insertLeaf H i z n v p).1 := by
  induction i generalizing z n v p with
  | zero => rfl
  | succ i ih => by_cases bit : n%2=0 <;> simp [prefixRoot,insertLeaf,bit,ih]

private theorem observe_out (d : Nat) (z : A) (n : Nat) (x : Option A) (p : Nat→A) (i : Nat) (hi : d≤i) :
    observe H d z n x p i=p i := by
  induction d generalizing z n x p i with
  | zero => rfl
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [observe,Nat.add_one_ne_zero,ite_false,Nat.add_one_sub_one]
      exact ih _ _ _ _ i (by omega)

/-- Read the source-compatible cache. At an unfinished left block, inserting the
empty leaf at the present frontier calculates that block's padded root. -/
def publicCache (d : Nat) (z : A) (n : Nat) (p : Nat→A) (i : Nat) : A :=
  if decide (i<d) && n/2^i%2==0 && n%2^i != 0 then (insertLeaf H i z n z p).1 else p i

private theorem public_eq (d : Nat) (z : A) (n : Nat) (p : Nat→A) :
    publicCache H d z n p=observe H d z n none p := by
  funext i
  by_cases hi : i<d
  · rw [←getter_eq H i d hi]
    simp [publicCache,hi,getter,prefix_eq]
  · simp [publicCache,hi,observe_out H d z n none p i (by omega)]

/-- Insert a leaf into the stored frontier. A register is assigned the completed
left subtree exactly when this index has i trailing ones and a zero at bit i. -/
def commit (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat→A) (i : Nat) : A :=
  if decide (i<d) && n/2^i%2==0 && n%2^i+1==2^i then (insertLeaf H i z n v p).1 else p i

private theorem commit_eq (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat→A) :
    commit H d z n v p=storeOnly H d n v p := by
  funext i
  induction d generalizing z n v p i with
  | zero => simp [commit,storeOnly]
  | succ d ih =>
    cases i with
    | zero => by_cases bit : n%2=0 <;> simp [storeOnly,commit,bit,Nat.mod_one,insertLeaf]
    | succ i =>
      have div : n/2^(i+1)=n/2/2^i := by rw [Nat.pow_succ',Nat.div_div_eq_div_mul]
      have rem : n%2^(i+1)=n%2+2*(n/2%2^i) := by rw [Nat.pow_succ',Nat.mod_mul]
      by_cases bit : n%2=0
      · have no : ¬(n%2^(i+1)+1 = 2^(i+1)) := by rw [rem,Nat.pow_succ,bit]; omega
        simp [storeOnly,commit,bit,no]
      · rw [storeOnly,ite_eq_right bit]
        simp only [Nat.add_one_ne_zero,ite_false,Nat.add_one_sub_one]
        rw [←ih (H z z)]
        have eq : n%2^(i+1)+1=2^(i+1) ↔ n/2%2^i+1=2^i := by rw [rem,Nat.pow_succ]; omega
        simp [commit,div,eq,insertLeaf,bit]

private theorem hash_eq (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat→A) (c : Bool) :
    (update H d z n v c p).1=(insertLeaf H d z n v p).1 := by
  induction d generalizing z n v p c with
  | zero => rfl
  | succ d ih => by_cases bit : n%2=0 <;> simp [update,insertLeaf,bit,ih]

/-- Evaluate only the last root in a nonempty batch. The preceding leaves update
the carry registers. The input index advances exactly once per leaf. -/
def flush (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat→A) : A × (Nat→A) :=
  let st := xs.foldl (fun (st : Nat × (Nat→A)) a => (st.1+1,commit H d z st.1 a st.2)) (n,p)
  ((insertLeaf H d z st.1 last st.2).1,commit H d z st.1 last st.2)

private theorem flush_eq (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat→A) :
    flush H d z last xs n p=batch H d z last xs n p := by
  induction xs generalizing n p with
  | nil => exact Prod.ext (hash_eq H d z n last p true).symm ((commit_eq H d z n last p).trans (store_eq H d z n last p))
  | cons a xs ih => simpa only [batch,flush,List.foldl_cons,commit_eq] using ih (n+1) (storeOnly H d n a p)


/-- A nonempty batch computes the full Merkle root under the credited insertion
invariant, preserves every public eager register, and stores one completed branch
per leaf except at the final leaf of a full tree. -/
theorem implementation (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat → A)
    (law : InsertionLaw H d z) (room : n+xs.length<2^d) :
    let r := flush H d z last xs n p
    let e := eagerBatch H d z last xs n (publicCache H d z n p)
    let stop := n+xs.length+1
    (∀ l, (∀ k,n<k → l k=z) → MerkleInv H d (publicCache H d z n p) n l →
      r.1=treeRoot H d (overlay last xs n l)) ∧
    r.1=e.1 ∧ (∀ i<d, publicCache H d z stop r.2 i=e.2 i) ∧
    batchStores d (xs.length+1) n = xs.length+1 - (if stop=2^d then 1 else 0) := by
  simp only [flush_eq,public_eq]
  obtain ⟨root,eq,cells,cost⟩ := batch_spec H d z last xs n p law room
  exact ⟨root,eq,fun i hi => (getter_eq H i d hi z _ _).symm.trans (cells i hi),cost⟩

/-- Fold a nonempty interval while passing the physical index to each transition. -/
def interval {S R : Type} (advance : Nat→A→S→S) (finish : Nat→A→S→R)
    (xs : List A) (last : A) (n : Nat) (initial : S) : R :=
  let st := xs.foldl (fun (st : Nat × S) a => (st.1+1,advance st.1 a st.2)) (n,initial)
  finish st.1 last st.2

/-- The eager insertion loop of the reference implementation, with the last root exposed. -/
def dense (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat→A) :=
  interval (fun j v q => (insertLeaf H d z j v q).2) (insertLeaf H d z) xs last n p

/-- The full leaf array after the last write, including all unchanged coordinates. -/
def leavesAfter (last : A) (xs : List A) (n : Nat) (l : Nat→A) : Nat→A :=
  let put := fun (i : Nat) (x : A) (s : Nat → A) j => if j=i then x else s j
  interval put put xs last n l

private theorem dense_eq (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat→A) :
    dense H d z last xs n p=eagerBatch H d z last xs n p := by
  induction xs generalizing n p with
  | nil => rfl
  | cons a xs ih => exact ih (n+1) _

private theorem leaves_eq (last : A) (xs : List A) (n : Nat) (l : Nat→A) :
    leavesAfter last xs n l=overlay last xs n l := by
  induction xs generalizing n l with
  | nil => rfl
  | cons a xs ih => exact ih (n+1) _

/-- A write to level i occurs at precisely the midpoints of intervals of length 2^(i+1). -/
def carryAt (n i : Nat) : Bool := (n+1)%(2*2^i)==2^i

private theorem carry_iff (n i : Nat) : carryAt n i ↔ n/2^i%2=0 ∧ n%2^i+1=2^i := by
  let a := 2^i
  have pos : 0<a := Nat.two_pow_pos _
  have small := Nat.mod_lt n pos
  have qr := Nat.mod_add_div n a
  have decomp : n%(2*a)=n%a + a*(n/a%2) := by rw [Nat.mul_comm 2 a,Nat.mod_mul]
  have bound := Nat.mod_lt n (by omega : 0<2*a)
  have step : (n+1)%(2*a)=(n%(2*a)+1)%(2*a) := (Nat.mod_add_mod n (2*a) 1).symm
  simp only [carryAt,beq_iff_eq]
  change (n+1)%(2*a)=a ↔ n/a%2=0 ∧ n%a+1=a
  rw [step]
  by_cases odd : n/a%2=0
  · rw [decomp,odd,Nat.mul_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
    simp
  · have one : n/a%2=1 := by omega
    rw [decomp,one,Nat.mul_one]
    by_cases endpt : n%a+1=a
    · have eq : n%a+a+1=2*a := by omega
      rw [eq,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Physical commit expressed as one congruence and one local subtree read. -/
def carryUpdate (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat→A) (i : Nat) : A :=
  if decide (i<d) && carryAt n i then (insertLeaf H i z n v p).1 else p i

private theorem carry_eq (d : Nat) (z : A) (n : Nat) (v : A) (p : Nat→A) :
    carryUpdate H d z n v p=commit H d z n v p := by
  funext i
  simp [carryUpdate,commit,carry_iff,and_assoc]

/-- Carry-only updates on the prefix, then materialize the last root and its public frontier. -/
def settle (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat→A) :=
  interval (carryUpdate H d z) (fun j v q => ((insertLeaf H d z j v q).1,carryUpdate H d z j v q))
    xs last n p

private theorem settle_eq (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat→A) :
    settle H d z last xs n p=flush H d z last xs n p := by
  simp only [settle,interval,flush,carry_eq]


private theorem rollover (j a : Nat) (pos : 0<a) : 2*a ∣ j+a+1 ↔ (j+1)%(2*a)=a := by
  rw [Nat.dvd_iff_mod_eq_zero,show j+a+1=j+1+a by omega,←Nat.mod_add_mod]
  have lim := Nat.mod_lt (j+1) (by omega : 0<2*a)
  by_cases small : (j+1)%(2*a)+a<2*a
  · rw [Nat.mod_eq_of_lt small]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : (j+1)%(2*a)+a≥2*a),Nat.mod_eq_of_lt (by omega)]; omega

/-- Number of physical writes to one register across a contiguous nonempty or empty batch. -/
def writesAt (n m i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j total => total + if carryAt (n+j) i then 1 else 0) m

private theorem write_frequency (n m i : Nat) :
    writesAt n m i=(n+m+2^i)/(2*2^i)-(n+2^i)/(2*2^i) := by
  induction m with
  | zero => simp [writesAt]; rfl
  | succ m ih =>
    let a := 2^i
    have pos : 0<a := Nat.two_pow_pos _
    have before : (n+a)/(2*a)≤(n+m+a)/(2*a) := Nat.div_le_div_right (by omega)
    have bound := rollover (n+m) a pos
    change writesAt n m i=(n+m+a)/(2*a)-(n+a)/(2*a) at ih
    change writesAt n (m+1) i=(n+(m+1)+a)/(2*a)-(n+a)/(2*a)
    rw [show writesAt n (m+1) i=writesAt n m i+if carryAt (n+m) i then 1 else 0 by rfl,ih,show n+(m+1)+a=(n+m+a)+1 by omega,Nat.succ_div]
    change _+(if (n+m+1)%(2*a)==a then 1 else 0)=_
    by_cases eq : (n+m+1)%(2*a)=a
    · have yes := bound.2 eq
      simp [eq,yes]; omega
    · have no : ¬2*a∣n+m+a+1 := fun h => eq (bound.1 h)
      simp [eq,no]

private theorem using_law {P Q : Prop} (law : P) (derive : P → Q) : Q := derive law

/-- Each nonempty batch has the same full-tree root and every public cache value
as eager insertion. The periodic count gives the exact number of assigned values
at each physical frontier register, including batches that fill the tree. -/
theorem result (d : Nat) (z last : A) (xs : List A) (n : Nat) (p : Nat → A)
    (room : n+xs.length<2^d) :
    let r := settle H d z last xs n p
    let e := dense H d z last xs n (publicCache H d z n p)
    let stop := n+xs.length+1
    (∀ l, (∀ k,n<k → l k=z) → MerkleInv H d (publicCache H d z n p) n l →
      r.1=treeRoot H d (leavesAfter last xs n l)) ∧
    r.1=e.1 ∧ (∀ i<d, publicCache H d z stop r.2 i=e.2 i) ∧
    ∀ i<d,writesAt n (xs.length+1) i=(stop+2^i)/(2*2^i)-(n+2^i)/(2*2^i) := by
  refine using_law (P := InsertionLaw H d z) ((B_d23c9b2adc2fe7f5e27c746c9555421adc71b436794827d002fdb561df867054.Contribution.result.2.2 H d z).2) (fun law => ?_)
  simp only [settle_eq,dense_eq,leaves_eq]
  obtain ⟨root,eq,cells,_⟩ := implementation H d z last xs n p law room
  exact ⟨root,eq,cells,fun i _ => by simpa only [Nat.add_assoc] using write_frequency n (xs.length+1) i⟩
end PoolCarry

end B_1acc017e7a4762a19da2c84696f771b656551aa1caccd90a5f09e4589af20b61

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineDegrees

/-! Exhaust all fifth-genus primitive descendants and then restore the two lower degrees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

open Universal WP.Analysis.DifferentialPolynomials

def AtTop (v : List ℕ → ℝ) : Prop :=
  v [2,2,2,2,2,2,2,2,2,2,2,2] = 0 ∧
  v [2,2,2,2,2,2,2,2,2,2,3] = 0 ∧
  v [2,2,2,2,2,2,2,2,2,4] = 0 ∧
  v [2,2,2,2,2,2,2,2,3,3] = 0 ∧
  v [2,2,2,2,2,2,2,2,5] = 0 ∧
  v [2,2,2,2,2,2,2,3,4] = 0 ∧
  v [2,2,2,2,2,2,2,6] = 0 ∧
  v [2,2,2,2,2,2,3,3,3] = 0 ∧
  v [2,2,2,2,2,2,3,5] = 0 ∧
  v [2,2,2,2,2,2,4,4] = 0 ∧
  v [2,2,2,2,2,2,7] = 0 ∧
  v [2,2,2,2,2,3,3,4] = 0 ∧
  v [2,2,2,2,2,3,6] = 0 ∧
  v [2,2,2,2,2,4,5] = 0 ∧
  v [2,2,2,2,2,8] = 0 ∧
  v [2,2,2,2,3,3,3,3] = 0 ∧
  v [2,2,2,2,3,3,5] = 0 ∧
  v [2,2,2,2,3,4,4] = 0 ∧
  v [2,2,2,2,3,7] = 0 ∧
  v [2,2,2,2,4,6] = 0 ∧
  v [2,2,2,2,5,5] = 0 ∧
  v [2,2,2,2,9] = 0 ∧
  v [2,2,2,3,3,3,4] = 0 ∧
  v [2,2,2,3,3,6] = 0 ∧
  v [2,2,2,3,4,5] = 0 ∧
  v [2,2,2,3,8] = 0 ∧
  v [2,2,2,4,4,4] = 0 ∧
  v [2,2,2,4,7] = 0 ∧
  v [2,2,2,5,6] = 0 ∧
  v [2,2,2,10] = 0 ∧
  v [2,2,3,3,3,3,3] = 0 ∧
  v [2,2,3,3,3,5] = 0 ∧
  v [2,2,3,3,4,4] = 0 ∧
  v [2,2,3,3,7] = 0 ∧
  v [2,2,3,4,6] = 0 ∧
  v [2,2,3,5,5] = 0 ∧
  v [2,2,3,9] = 0 ∧
  v [2,2,4,4,5] = 0 ∧
  v [2,2,4,8] = 0 ∧
  v [2,2,5,7] = 0 ∧
  v [2,2,6,6] = 0 ∧
  v [2,2,11] = 0 ∧
  v [2,3,3,3,3,4] = 0 ∧
  v [2,3,3,3,6] = 0 ∧
  v [2,3,3,4,5] = 0 ∧
  v [2,3,3,8] = 0 ∧
  v [2,3,4,4,4] = 0 ∧
  v [2,3,4,7] = 0 ∧
  v [2,3,5,6] = 0 ∧
  v [2,3,10] = 0 ∧
  v [2,4,4,6] = 0 ∧
  v [2,4,5,5] = 0 ∧
  v [2,4,9] = 0 ∧
  v [2,5,8] = 0 ∧
  v [2,6,7] = 0 ∧
  v [2,12] = 0 ∧
  v [3,3,3,3,3,3] = 0 ∧
  v [3,3,3,3,5] = 0 ∧
  v [3,3,3,4,4] = 0 ∧
  v [3,3,3,7] = 0 ∧
  v [3,3,4,6] = 0 ∧
  v [3,3,5,5] = 0 ∧
  v [3,3,9] = 0 ∧
  v [3,4,4,5] = 0 ∧
  v [3,4,8] = 0 ∧
  v [3,5,7] = 0 ∧
  v [3,6,6] = 0 ∧
  v [3,11] = 0 ∧
  v [4,4,4,4] = 0 ∧
  v [4,4,7] = 0 ∧
  v [4,5,6] = 0 ∧
  v [4,10] = 0 ∧
  v [5,5,5] = 0 ∧
  v [5,9] = 0 ∧
  v [6,8] = 0 ∧
  v [7,7] = 0 ∧
  v [13] = 0

private def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | _+1, 0, _ => [[]]
  | n+1, m+1, l =>
    ((List.range (m+3)).filter (l ≤ ·)).flatMap fun x =>
      (partitions n (m+2-x) x).map (x :: ·)

private theorem bounded (d : List ℕ) (hp : ∀ i ∈ d, 1 ≤ i) : d.length ≤ d.sum := by
  induction d with
  | nil => simp
  | cons x d ih =>
    rw [List.forall_mem_cons] at hp
    have := ih hp.2
    rw [List.sum_cons,List.length_cons]
    omega

private theorem covers (d : List ℕ) (l m n : ℕ) (hl : 2 ≤ l) (hn : m ≤ n)
    (hp : ∀ i ∈ d, l ≤ i) (hs : d.Pairwise (· ≤ ·)) (hd : d.sum = m + d.length) :
    d ∈ partitions n m l := by
  induction d generalizing l m n with
  | nil =>
    simp only [List.sum_nil,List.length_nil,add_zero] at hd
    subst m
    cases n <;> simp [partitions]
  | cons x d ih =>
    rw [List.sum_cons,List.length_cons] at hd
    rw [List.forall_mem_cons] at hp
    rw [List.pairwise_cons] at hs
    have h := bounded d (fun i hi => by have := hp.2 i hi; omega)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [partitions,List.mem_flatMap]
    refine ⟨x,?_,List.mem_map.mpr ⟨d,?_,rfl⟩⟩
    · simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
      omega
    exact ih x _ _ (by omega) (by omega) hs.1 hs.2 (by omega)

set_option maxHeartbeats 10000000 in
-- Reduce the sorted weight-twelve recursion by kernel computation.
set_option maxRecDepth 16384 in
private theorem rows :
    partitions 12 12 2 =
      [[2,2,2,2,2,2,2,2,2,2,2,2], [2,2,2,2,2,2,2,2,2,2,3], [2,2,2,2,2,2,2,2,2,4],
      [2,2,2,2,2,2,2,2,3,3], [2,2,2,2,2,2,2,2,5], [2,2,2,2,2,2,2,3,4], [2,2,2,2,2,2,2,6],
      [2,2,2,2,2,2,3,3,3], [2,2,2,2,2,2,3,5], [2,2,2,2,2,2,4,4], [2,2,2,2,2,2,7],
      [2,2,2,2,2,3,3,4], [2,2,2,2,2,3,6], [2,2,2,2,2,4,5], [2,2,2,2,2,8], [2,2,2,2,3,3,3,3],
      [2,2,2,2,3,3,5], [2,2,2,2,3,4,4], [2,2,2,2,3,7], [2,2,2,2,4,6], [2,2,2,2,5,5],
      [2,2,2,2,9], [2,2,2,3,3,3,4], [2,2,2,3,3,6], [2,2,2,3,4,5], [2,2,2,3,8], [2,2,2,4,4,4],
      [2,2,2,4,7], [2,2,2,5,6], [2,2,2,10], [2,2,3,3,3,3,3], [2,2,3,3,3,5], [2,2,3,3,4,4],
      [2,2,3,3,7], [2,2,3,4,6], [2,2,3,5,5], [2,2,3,9], [2,2,4,4,5], [2,2,4,8], [2,2,5,7],
      [2,2,6,6], [2,2,11], [2,3,3,3,3,4], [2,3,3,3,6], [2,3,3,4,5], [2,3,3,8], [2,3,4,4,4],
      [2,3,4,7], [2,3,5,6], [2,3,10], [2,4,4,6], [2,4,5,5], [2,4,9], [2,5,8], [2,6,7], [2,12],
      [3,3,3,3,3,3], [3,3,3,3,5], [3,3,3,4,4], [3,3,3,7], [3,3,4,6], [3,3,5,5], [3,3,9],
      [3,4,4,5], [3,4,8], [3,5,7], [3,6,6], [3,11], [4,4,4,4], [4,4,7], [4,5,6], [4,10],
      [5,5,5], [5,9], [6,8], [7,7], [13]] := by
  decide

set_option maxHeartbeats 8500000 in
-- Match the sorted list against all primitive degrees.
set_option maxRecDepth 16384 in
private theorem regular (P : PsiTheory) (h : AtTop (signed P 5)) (d : List ℕ)
    (hp : ∀ i ∈ d, 2 ≤ i) (hd : d.sum = 12 + d.length) : signed P 5 d = 0 := by
  let le : ℕ → ℕ → Bool := fun i j => decide (i ≤ j)
  have hs : (d.mergeSort le).Pairwise (· ≤ ·) := by
    simpa [le] using List.pairwise_mergeSort (le := le)
      (by simp [le]; omega) (by simp [le]; omega) d
  have he := List.mergeSort_perm d le
  rw [signed,defect_perm P 5 _ _ (he.symm.map Int.ofNat)]
  change signed P 5 (d.mergeSort le) = 0
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18,
      u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, u29, u30, u31, u32, u33, u34, u35, u36,
      u37, u38, u39, u40, u41, u42, u43, u44, u45, u46, u47, u48, u49, u50, u51, u52, u53, u54,
      u55, u56, u57, u58, u59, u60, u61, u62, u63, u64, u65, u66, u67, u68, u69, u70, u71, u72,
      u73, u74, u75, u76⟩ := h
  have hc := covers _ 2 12 12 (by decide) le_rfl (fun i hi => hp i (he.mem_iff.mp hi)) hs
    (by rw [he.sum_eq,he.length_eq,hd])
  rw [rows] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact u0
  · exact u1
  · exact u2
  · exact u3
  · exact u4
  · exact u5
  · exact u6
  · exact u7
  · exact u8
  · exact u9
  · exact u10
  · exact u11
  · exact u12
  · exact u13
  · exact u14
  · exact u15
  · exact u16
  · exact u17
  · exact u18
  · exact u19
  · exact u20
  · exact u21
  · exact u22
  · exact u23
  · exact u24
  · exact u25
  · exact u26
  · exact u27
  · exact u28
  · exact u29
  · exact u30
  · exact u31
  · exact u32
  · exact u33
  · exact u34
  · exact u35
  · exact u36
  · exact u37
  · exact u38
  · exact u39
  · exact u40
  · exact u41
  · exact u42
  · exact u43
  · exact u44
  · exact u45
  · exact u46
  · exact u47
  · exact u48
  · exact u49
  · exact u50
  · exact u51
  · exact u52
  · exact u53
  · exact u54
  · exact u55
  · exact u56
  · exact u57
  · exact u58
  · exact u59
  · exact u60
  · exact u61
  · exact u62
  · exact u63
  · exact u64
  · exact u65
  · exact u66
  · exact u67
  · exact u68
  · exact u69
  · exact u70
  · exact u71
  · exact u72
  · exact u73
  · exact u74
  · exact u75
  · exact u76

private theorem primitive (P : PsiTheory) (h : AtTop (signed P 5)) (d : List ℤ)
    (hp : ∀ i ∈ d, 2 ≤ i) (hd : d.sum = 3 * (5 : ℤ) - 3 + d.length) :
    geometricPsi 5 d = P.psi 5 d := by
  let e := d.map Int.toNat
  have he : e.map Int.ofNat = d := by
    unfold e
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => Int.toNat_of_nonneg
      (by have := hp i hi; omega)) |>.trans (List.map_id _)
  have hs : (e.sum : ℤ) = d.sum := by
    rw [← he]
    simp
    rfl
  have hl : e.length = d.length := List.length_map _
  have hit := regular P h e (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := hp j hj
    omega) (by omega)
  simpa [signed,defect,he,sub_eq_zero] using hit

theorem of_top (P : PsiTheory) (h : AtTop (signed P 5)) (d : List ℤ) : geometricPsi 5 d = P.psi
      5 d := by
  suffices ∀ n, ∀ L : List ℤ, L.length = n → geometricPsi 5 L = P.psi 5 L from
    this d.length d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hL
    exact Descendant.reduce P geometricPsi_dilaton 5 L
      (fun e he => ih e.length (he.trans_eq hL) e rfl) (fun hp hd _ =>
        primitive P h L hp hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

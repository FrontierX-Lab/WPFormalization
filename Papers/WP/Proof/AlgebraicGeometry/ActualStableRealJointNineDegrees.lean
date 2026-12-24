import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalGluing

/-! Genus four. The thirty top lists suffice for every pure descendant. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

def AtTop (P : PsiTheory) : Prop :=
  signed P 4 [2,2,2,2,2,2,2,2,2] = 0 ∧
  signed P 4 [2,2,2,2,2,2,2,3] = 0 ∧
  signed P 4 [2,2,2,2,2,2,4] = 0 ∧
  signed P 4 [2,2,2,2,2,3,3] = 0 ∧
  signed P 4 [2,2,2,2,2,5] = 0 ∧
  signed P 4 [2,2,2,2,3,4] = 0 ∧
  signed P 4 [2,2,2,2,6] = 0 ∧
  signed P 4 [2,2,2,3,3,3] = 0 ∧
  signed P 4 [2,2,2,3,5] = 0 ∧
  signed P 4 [2,2,2,4,4] = 0 ∧
  signed P 4 [2,2,2,7] = 0 ∧
  signed P 4 [2,2,3,3,4] = 0 ∧
  signed P 4 [2,2,3,6] = 0 ∧
  signed P 4 [2,2,4,5] = 0 ∧
  signed P 4 [2,2,8] = 0 ∧
  signed P 4 [2,3,3,3,3] = 0 ∧
  signed P 4 [2,3,3,5] = 0 ∧
  signed P 4 [2,3,4,4] = 0 ∧
  signed P 4 [2,3,7] = 0 ∧
  signed P 4 [2,4,6] = 0 ∧
  signed P 4 [2,5,5] = 0 ∧
  signed P 4 [2,9] = 0 ∧
  signed P 4 [3,3,3,4] = 0 ∧
  signed P 4 [3,3,6] = 0 ∧
  signed P 4 [3,4,5] = 0 ∧
  signed P 4 [3,8] = 0 ∧
  signed P 4 [4,4,4] = 0 ∧
  signed P 4 [4,7] = 0 ∧
  signed P 4 [5,6] = 0 ∧
  signed P 4 [10] = 0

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

private theorem rows :
    partitions 9 9 2 =
      [[2,2,2,2,2,2,2,2,2], [2,2,2,2,2,2,2,3], [2,2,2,2,2,2,4], [2,2,2,2,2,3,3],
       [2,2,2,2,2,5], [2,2,2,2,3,4], [2,2,2,2,6], [2,2,2,3,3,3],
       [2,2,2,3,5], [2,2,2,4,4], [2,2,2,7], [2,2,3,3,4],
       [2,2,3,6], [2,2,4,5], [2,2,8], [2,3,3,3,3],
       [2,3,3,5], [2,3,4,4], [2,3,7], [2,4,6],
       [2,5,5], [2,9], [3,3,3,4], [3,3,6],
       [3,4,5], [3,8], [4,4,4], [4,7],
       [5,6], [10]] := by
  decide

private theorem regular (P : PsiTheory) (h : AtTop P) (d : List ℕ)
    (hp : ∀ i ∈ d, 2 ≤ i) (hd : d.sum = 9 + d.length) : signed P 4 d = 0 := by
  let le : ℕ → ℕ → Bool := fun i j => decide (i ≤ j)
  have hs : (d.mergeSort le).Pairwise (· ≤ ·) := by
    simpa [le] using List.pairwise_mergeSort (le := le)
      (by simp [le]; omega) (by simp [le]; omega) d
  have he := List.mergeSort_perm d le
  rw [signed,defect_perm P 4 _ _ (he.symm.map Int.ofNat)]
  change signed P 4 (d.mergeSort le) = 0
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
    h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30⟩ := h
  have hc := covers _ 2 9 9 (by decide) le_rfl (fun i hi => hp i (he.mem_iff.mp hi)) hs
    (by rw [he.sum_eq,he.length_eq,hd])
  rw [rows] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with
    h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30

private theorem primitive (P : PsiTheory) (h : AtTop P) (d : List ℤ)
    (hp : ∀ i ∈ d, 2 ≤ i) (hd : d.sum = 3 * (4 : ℤ) - 3 + d.length) :
    geometricPsi 4 d = P.psi 4 d := by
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

theorem of_top (P : PsiTheory) (h : AtTop P) (d : List ℤ) : geometricPsi 4 d = P.psi 4 d := by
  suffices ∀ n, ∀ L : List ℤ, L.length = n → geometricPsi 4 L = P.psi 4 L from
    this d.length d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hL
    exact Descendant.reduce P geometricPsi_dilaton 4 L
      (fun e he => ih e.length (he.trans_eq hL) e rfl) (fun hp hd _ =>
        primitive P h L hp hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

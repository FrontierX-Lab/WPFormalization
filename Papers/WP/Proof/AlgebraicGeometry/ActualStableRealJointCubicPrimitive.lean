import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPrimitive

/-! Genus three. The eleven top lists suffice for every pure descendant. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

def AtTop (P : PsiTheory) : Prop :=
  mixedGap P 3 [2,2,2,2,2,2] 0 = 0 ∧
  mixedGap P 3 [2,2,2,2,3] 0 = 0 ∧
  mixedGap P 3 [2,2,2,4] 0 = 0 ∧
  mixedGap P 3 [2,2,3,3] 0 = 0 ∧
  mixedGap P 3 [2,2,5] 0 = 0 ∧
  mixedGap P 3 [2,3,4] 0 = 0 ∧
  mixedGap P 3 [2,6] 0 = 0 ∧
  mixedGap P 3 [3,3,3] 0 = 0 ∧
  mixedGap P 3 [3,5] 0 = 0 ∧
  mixedGap P 3 [4,4] 0 = 0 ∧
  mixedGap P 3 [7] 0 = 0

private theorem classify (d : List ℕ) (hp : ∀ i ∈ d, 2 ≤ i)
    (hs : d.Pairwise (· ≤ ·)) (hd : d.sum = 6 + d.length) :
    d = [2,2,2,2,2,2] ∨ d = [2,2,2,2,3] ∨ d = [2,2,2,4] ∨ d = [2,2,3,3] ∨
    d = [2,2,5] ∨ d = [2,3,4] ∨ d = [2,6] ∨ d = [3,3,3] ∨ d = [3,5] ∨
    d = [4,4] ∨ d = [7] := by
  have hsize (l : List ℕ) (hl : ∀ i ∈ l, 2 ≤ i) : 2 * l.length ≤ l.sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.forall_mem_cons] at hl
      have := ih hl.2
      rw [List.sum_cons,List.length_cons]
      omega
  have hn : d.length ≤ 6 := by have := hsize d hp; omega
  clear hsize
  rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g,t⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at * <;> omega

private theorem regular (P : PsiTheory) (h : AtTop P) (d : List ℕ)
    (hp : ∀ i ∈ d, 2 ≤ i) (hd : d.sum = 6 + d.length) : mixedGap P 3 d 0 = 0 := by
  let le : ℕ → ℕ → Bool := fun i j => decide (i ≤ j)
  have hs : (d.mergeSort le).Pairwise (· ≤ ·) := by
    simpa [le] using List.pairwise_mergeSort (le := le)
      (by simp [le]; omega) (by simp [le]; omega) d
  have he := List.mergeSort_perm d le
  rw [mixed_perm P 3 he.symm]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  rcases classify _ (fun i hi => hp i (he.mem_iff.mp hi)) hs
    (by rw [he.sum_eq,he.length_eq,hd]) with
    h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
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

private theorem primitive (P : PsiTheory) (h : AtTop P) (d : List ℤ)
    (hp : ∀ i ∈ d, 2 ≤ i) (hd : d.sum = 3 * (3 : ℤ) - 3 + d.length) :
    geometricPsi 3 d = P.psi 3 d := by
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
  simpa [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed,defect,he,sub_eq_zero] using
    hit

theorem of_top (P : PsiTheory) (h : AtTop P) (d : List ℤ) : geometricPsi 3 d = P.psi 3 d := by
  suffices ∀ n, ∀ L : List ℤ, L.length = n → geometricPsi 3 L = P.psi 3 L from
    this d.length d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hL
    exact Descendant.reduce P geometricPsi_dilaton 3 L
      (fun e he => ih e.length (he.trans_eq hL) e rfl) (fun hp hd _ =>
        primitive P h L hp hd)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

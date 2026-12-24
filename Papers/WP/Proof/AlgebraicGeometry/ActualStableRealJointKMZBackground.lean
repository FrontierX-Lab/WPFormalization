import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPureField

/-! The background identity for signed Chern numbers, before numerical identification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace KMZ

abbrev pureValue (g : ℕ) (d : List ℕ) : ℝ := geometricPsi g (d.map Int.ofNat)

def backgroundSum (g : ℕ) (d : List ℕ) (m : ℕ) : ℝ :=
  ∑ l ∈ backgrounds m, pureValue g (d ++ backgroundDegrees l) *
    ∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial

private theorem backgroundSum_extend (g : ℕ) (d : List ℕ)
    (m k : ℕ) (hk : k ≤ m) :
    (∑ l ∈ backgroundVectors m m k,
      (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) *
        pureValue g (d ++ backgroundDegrees l)) = backgroundSum g d k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_backgroundVectors_zeroExtend k s (k + s) hk]
  apply Finset.sum_congr rfl
  intro l _
  rw [backgroundDegrees_zeroExtend, background_weight_zeroExtend]
  exact mul_comm _ _

private theorem count_insertion (g : ℕ) (d : List ℕ)
    (m : ℕ) (i : Fin m) :
    (∑ l ∈ backgrounds m, (l i : ℝ) *
      (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) *
      pureValue g (d ++ backgroundDegrees l)) =
      insertionCoeff i.val * backgroundSum g ((i.val + 2) :: d) (m - (i.val + 1)) := by
  let t : Fin m → ℝ := fun j => insertionCoeff j.val
  let F : (Fin m → ℕ) → ℝ := fun l =>
    pureValue g (((i.val + 2) :: d) ++ backgroundDegrees l)
  have hi : i.val + 1 ≤ m := i.isLt
  have hs := sum_background_raise i
    (show m - (i.val + 1) + (i.val + 1) ≤ m by omega) t F
  rw [Nat.sub_add_cancel hi, backgroundVectors_diagonal] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · apply Finset.sum_congr rfl
    intro l _
    by_cases h : 0 < l i
    · refine congrArg (fun x => (l i : ℝ) *
          (∏ j, t j ^ (l j) / (l j).factorial) * x) ?_
      have hp := ((background_cons_update_perm l i h).symm.append_left d).trans
        List.perm_middle
      exact geometricPsi_symmetry g _ _ (hp.map _)
    · have hz : l i = 0 := by omega
      simp [hz]
  · exact congrArg (insertionCoeff i.val * ·)
      (backgroundSum_extend g ((i.val + 2) :: d) m (m - (i.val + 1)) (Nat.sub_le _ _))

theorem backgroundSum_step (g : ℕ) (d : List ℕ) (m : ℕ) :
    (m : ℝ) * backgroundSum g d m =
      ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val *
        backgroundSum g ((i.val + 2) :: d) (m - (i.val + 1)) := by
  have hswap (i : Fin m) :
      ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val *
        backgroundSum g ((i.val + 2) :: d) (m - (i.val + 1)) =
      ∑ l ∈ backgrounds m, ((i.val + 1 : ℕ) : ℝ) *
        ((l i : ℝ) * (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) *
          pureValue g (d ++ backgroundDegrees l)) := by
    rw [mul_assoc, ← count_insertion, Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  unfold backgroundSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have h : ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * (l i : ℝ) = (m : ℝ) := by
    exact_mod_cast (mem_backgrounds_iff m l).mp hl
  generalize pureValue g (d ++ backgroundDegrees l) = v
  generalize (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) = w
  rw [← h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

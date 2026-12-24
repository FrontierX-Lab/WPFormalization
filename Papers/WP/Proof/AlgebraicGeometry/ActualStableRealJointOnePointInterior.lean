import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointPositive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopEndpoints

/-! The exact remaining one-point inequalities on any given geometric realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

variable {P : PsiTheory}

theorem degreeAt_unique (R S : IntersectionRealization.{0} P) {g k : ℕ}
    (hg : 1 ≤ g) (hk : k ≤ dimension g 1) :
    degreeAt (R.classes g 1) k = degreeAt (S.classes g 1) k := by
  have hs : Stable g 1 := by unfold Stable; omega
  have hd : ∑ _ : Fin 1, k ≤ dimension g 1 := by simpa only [Fin.sum_univ_one] using hk
  have h := (R.kappa_psi_transform g 1 (fun _ => k) hs hd).trans
    (S.kappa_psi_transform g 1 (fun _ => k) hs hd).symm
  simp only [Fin.sum_univ_one, mixedIntegral, Fin.prod_univ_one] at h
  exact (div_left_inj' (by positivity : ((dimension g 1 - k).factorial : ℝ) ≠ 0)).mp h

theorem row_iff (R : IntersectionRealization.{0} P) {g : ℕ} (hg : 2 ≤ g) :
    Nonempty (OnePointNefRealization.{0} P g) ↔
      (3 ≤ g → ∀ k, 1 ≤ k → k + 1 < dimension g 1 →
        degreeAt (R.classes g 1) (k - 1) * degreeAt (R.classes g 1) (k + 1) ≤
          degreeAt (R.classes g 1) k ^ 2) := by
  constructor
  · rintro ⟨N⟩ _ k hk hd
    rw [degreeAt_unique R N.realization (by omega) (by omega),
      degreeAt_unique R N.realization (k := k + 1) (by omega) hd.le,
      degreeAt_unique R N.realization (k := k) (by omega) (by omega)]
    exact N.calculus.teissier _ _ N.kappa_nef N.psi_nef k hk (by omega)
  intro h
  rcases hg.eq_or_lt with rfl|hg
  · exact ⟨genusTwoRealization R⟩
  have hm : MixedMinors (dimension g 1) (degreeAt (R.classes g 1)) := by
    apply mixedMinors_of_adjacent
    intro k hk hd
    refine ⟨(degreeAt_pos R (by omega) (by omega)).le, degreeAt_pos R (by omega) hd.le, ?_⟩
    by_cases he : k + 1 < dimension g 1
    · exact h hg k hk he
    rw [show k = dimension g 1 - 1 by omega]
    exact (OnePointTop.kappa_psi R g hg.le).le
  exact ⟨{
    realization := R
    calculus := {
      Nef := twoClassCone ((R.classes g 1).kappa₁) ((R.classes g 1).psi 0)
      teissier := fun _ _ ha hb => teissier_of_degreeRow _ _ _ hm ha hb }
    psi_nef := ⟨0,1,le_rfl,zero_le_one,by simp⟩
    kappa_nef := ⟨1,0,zero_le_one,le_rfl,by simp⟩ }⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

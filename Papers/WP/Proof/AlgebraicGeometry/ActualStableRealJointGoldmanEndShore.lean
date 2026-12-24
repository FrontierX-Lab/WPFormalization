import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndChart

/-! An oriented cusp period determines the side of its image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

theorem oriented_period_lift (periodChart : ℝ → ℍ ≃ₜ ℂ)
    (hc : Continuous fun p : ℝ × ℍ => periodChart p.1 p.2)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (P Q : SL₂)
    (r : ℝ) :
    ∃ N : unitInterval → ℂ ≃ₜ ℂ, (Continuous fun p : unitInterval × ℂ => N p.1 p.2) ∧
      N 0 = Homeomorph.refl ℂ ∧
      ∀ z : ℍ, N 1 (periodChart 0 z) = periodChart r (Q⁻¹ • F (P • z)) := by
  obtain ⟨iF,hI₀,hI₁,hI,_⟩ := hF
  obtain ⟨J,hJ₀,hJ₁,hJ,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk P) : PSL2)
  obtain ⟨K,hK₀,hK₁,hK,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk Q⁻¹) : PSL2)
  let E := periodChart 0
  let N (t : unitInterval) := E.symm.trans
    (((J t).trans ((iF t).trans (K t))).trans (periodChart (r * t)))
  let H := N 1
  have hN₀ : N 0 = Homeomorph.refl ℂ := by
    apply Homeomorph.ext
    intro z
    change periodChart (r * (0 : unitInterval)) (K 0 (iF 0 (J 0 (E.symm z)))) = z
    rw [show J 0 = Homeomorph.refl ℍ from hJ₀,show iF 0 = Homeomorph.refl ℍ from hI₀,
      show K 0 = Homeomorph.refl ℍ from hK₀]
    simp [E]
  have hN₁ (z : ℍ) : H (E z) = periodChart r (Q⁻¹ • F (P • z)) := by
    change periodChart (r * (1 : unitInterval)) (K 1 (iF 1 (J 1 (E.symm (E z))))) = _
    rw [show K 1 = Homeomorph.smul ((QuotientGroup.mk Q⁻¹) : PSL2) from hK₁,
      show iF 1 = F from hI₁,show J 1 = Homeomorph.smul ((QuotientGroup.mk P) : PSL2) from hJ₁,
      E.symm_apply_apply,show ((1 : unitInterval) : ℝ) = 1 from rfl,mul_one]
    rfl
  have hCJ : Continuous fun p : unitInterval × ℂ => J p.1 (E.symm p.2) :=
    hJ.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))
  have hCI : Continuous fun p : unitInterval × ℂ => iF p.1 (J p.1 (E.symm p.2)) :=
    hI.comp (continuous_fst.prodMk hCJ)
  have hCK : Continuous fun p : unitInterval × ℂ => K p.1 (iF p.1 (J p.1 (E.symm p.2))) :=
    hK.comp (continuous_fst.prodMk hCI)
  have hCN : Continuous fun p : unitInterval × ℂ => N p.1 p.2 :=
    hc.comp (((continuous_const (y := r)).mul
      ((continuous_subtype_val : Continuous fun t : unitInterval => (t : ℝ)).comp
        (continuous_fst (Y := ℂ)))).prodMk hCK)
  exact ⟨N,hCN,hN₀,hN₁⟩

theorem period_shore (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (P Q : SL₂)
    (r B : ℝ) (hB : B ≠ 0)
    (hPeriod : ∀ y : ℍ, periodChart r (Q⁻¹ • F (P • ((1 : ℝ) +ᵥ y))) =
      planeVerticalTranslation B (periodChart r (Q⁻¹ • F (P • y)))) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, R < |(periodChart 0 (P⁻¹ • z)).re| →
      0 < (B * (periodChart 0 (P⁻¹ • z)).re) * (periodChart r (Q⁻¹ • F z)).re := by
  obtain ⟨N,hCN,hN₀,hN₁⟩ :=
    oriented_period_lift periodChart continuous_periodChart F hF P Q r
  let E := periodChart 0
  let H := N 1
  change ∀ z : ℍ, H (E z) = _ at hN₁
  have hP (z : ℂ) : H (planeVerticalTranslation 1 z) = planeVerticalTranslation B (H z) := by
    obtain ⟨v,rfl⟩ := E.surjective z
    change H (planeVerticalTranslation 1 (periodChart 0 v)) = _
    rw [← period_translate,show periodChart 0 = E from rfl,hN₁,hN₁]
    exact hPeriod v
  obtain ⟨R,hR,hSign⟩ :=
    periodic_plane_transverse_sign_unbased H N hCN hN₀ rfl 1 B zero_lt_one hB hP
  refine ⟨R,hR,fun z hz => ?_⟩
  have h := hSign (E (P⁻¹ • z)) hz
  rw [hN₁,smul_inv_smul] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

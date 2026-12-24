import Papers.WP.Proof.Spectral.Funnel.Energy.ActualFunnelDirichletForm
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CutoffProduct

/-! The literal complete hyperbolic cyclic cover has quarter-energy control for
all compact smooth tests. Its outward and inward radial ends are both included. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

variable (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
local notation "Γ" => Subgroup.zpowers g

private theorem hyperbolic_cyclic_period_injective {B : Set ℝ} :
    InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart g hg).symm '' (B ×ˢ Ico (0 : ℝ) 1)) := by
  let E := axialFermiChart g hg
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hEq
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hEq
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
  change (a : SL(2, ℝ)) • E.symm p = E.symm q at ha
  rw [← hn] at ha
  have h := congrArg E ha
  rw [axialFermiChart_zpow g hg, E.apply_symm_apply, E.apply_symm_apply] at h
  have hT : p.2 + (n : ℝ) = q.2 := congrArg Prod.snd h
  have hp0 : 0 ≤ p.2 := hp.2.1
  have hp1 : p.2 < 1 := hp.2.2
  have hq0 : 0 ≤ q.2 := hq.2.1
  have hq1 : q.2 < 1 := hq.2.2
  have hn₁ : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have hn₂ : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have hZero : n = 0 := by omega
  simpa [hZero] using ha

private theorem exists_hyperbolic_cyclic_period_representative
    (z : ℍ) : ∃ p : ℝ × ℝ, p.2 ∈ Ico (0 : ℝ) 1 ∧ p.1 = (axialFermiChart g hg z).1 ∧
      OrbitSurface.projection Γ ((axialFermiChart g hg).symm p) = OrbitSurface.projection Γ z := by
  let E := axialFermiChart g hg
  let γ : Γ := ⟨g, Subgroup.mem_zpowers g⟩
  let n : ℤ := -⌊(E z).2⌋
  let y := (γ ^ n : Γ) • z
  have hy : E y = ((E z).1, (E z).2 + (n : ℝ)) := axialFermiChart_zpow g hg n z
  have hθ : (E z).2 + (n : ℝ) ∈ Ico (0 : ℝ) 1 := by
    dsimp only [n]
    rw [Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (E z).2], by linarith [Int.lt_floor_add_one (E z).2]⟩
  refine ⟨E y, ?_, ?_, ?_⟩
  · rw [hy]
    exact hθ
  · rw [hy]
  · change OrbitSurface.projection Γ (E.symm (E y)) = _
    rw [E.symm_apply_apply]
    exact OrbitSurface.projection_smul Γ (γ ^ n) z

include hg in
/-- The compactly supported Rayleigh inequality on the original complete
hyperbolic cyclic quotient, with the original quotient measure and gradient. -/
theorem actual_hyperbolic_cyclic_compact_rayleigh_quarter
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huK : HasCompactSupport u) :
    let hu₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ q, complexSurfaceGradientDensity Γ u hu₁ q ∂OrbitSurface.area Γ := by
  intro hu₁
  let E := axialFermiChart g hg
  let J := quotientHomeomorph g hg
  let r (q : OrbitSurface Γ) := Real.arsinh (J q).1
  have hR : Continuous r := Real.continuous_arsinh.comp (continuous_fst.comp J.continuous)
  have hCoords (z : ℍ) : r (OrbitSurface.projection Γ z) = (E z).1 := by
    dsimp [r, J, E]
    rw [axialFermiChart_formula]
  obtain ⟨K, hK⟩ := huK.isCompact.exists_bound_of_continuousOn hR.continuousOn
  let M := max K 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right K 0]
  have hKlt : K < M := (le_max_left K 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hSupport (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ tsupport u) : |(E z).1| < M := by
    have h := hK (OrbitSurface.projection Γ z) hz
    change ‖r (OrbitSurface.projection Γ z)‖ ≤ K at h
    rw [hCoords, Real.norm_eq_abs] at h
    exact h.trans_lt hKlt
  let γ : Γ := ⟨g, Subgroup.mem_zpowers g⟩
  let S : Set (ℝ × ℝ) := Ioc (-M) M ×ˢ Ico (0 : ℝ) 1
  let T := OrbitSurface.projection Γ '' (E.symm '' S)
  have hInj : InjOn (OrbitSurface.projection Γ) (E.symm '' S) :=
    hyperbolic_cyclic_period_injective g hg
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ico
  have hT : MeasurableSet T :=
    (E.symm.measurableEmbedding.measurableSet_image.mpr hS).image_of_measurable_injOn
      (OrbitSurface.measurable_projection Γ) hInj
  have hMass : tsupport u ⊆ T := by
    intro q hq
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    obtain ⟨p, hp, hr, he⟩ := exists_hyperbolic_cyclic_period_representative g hg z
    have hB := abs_lt.mp (hSupport z hq)
    exact ⟨E.symm p, ⟨p, ⟨⟨hr ▸ hB.1, hr ▸ hB.2.le⟩, hp⟩, rfl⟩, he⟩
  have hZero (r t : ℝ) (hr : |r| = M) : u (OrbitSurface.projection Γ (E.symm (r, t))) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hb := hSupport (E.symm (r, t)) h
    rw [E.apply_symm_apply, hr] at hb
    exact lt_irrefl _ hb
  have hBand := actual_fermi_band_smooth_dirichlet_rayleigh_lower Γ γ hg (-M) M
    (by linarith) u hu₁ hInj (fun t _ => hZero _ t (by rw [abs_neg, abs_of_pos hM]))
    (fun t _ => hZero _ t (abs_of_pos hM))
  change (1 / 4 : ℝ) * (∫ q in T, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
    ∫ q in T, complexSurfaceGradientDensity Γ u hu₁ q ∂OrbitSurface.area Γ at hBand
  have hMassEq : (∫ q in T, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) =
      ∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun q hq => by
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hq (hMass hs)), norm_zero]
      norm_num
  rw [hMassEq] at hBand
  let e := complexSurfaceGradientDensity Γ u hu₁
  have heZ (q : OrbitSurface Γ) (hq : q ∉ tsupport u) : e q = 0 :=
    ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ u hu₁ q hq
  have heK : HasCompactSupport e := huK.isCompact.of_isClosed_subset (isClosed_tsupport e)
    (closure_minimal (fun q hq => by_contra fun hn => hq (heZ q hn)) (isClosed_tsupport u))
  have heI : Integrable e (OrbitSurface.area Γ) :=
    (continuous_complexSurfaceGradientDensity Γ u hu₁).integrable_of_hasCompactSupport heK
  exact hBand.trans (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun q => complexSurfaceGradientDensity_nonneg Γ u hu₁ q) heI)

end WP.V5.Spectral.Classical

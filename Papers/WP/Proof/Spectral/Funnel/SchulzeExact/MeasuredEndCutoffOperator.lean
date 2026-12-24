import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndInclusion
import Papers.WP.Proof.Spectral.ActualQuotientPDE
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! An original measured end has the exact compact or exterior cutoff
pullback on the original L² spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped ENNReal NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- A bounded multiplier in a measured embedded region defines a genuine
bounded cutoff between the original Hilbert spaces. Its representative is
valid for arbitrary original L² classes. -/
theorem exists_measured_region_cutoff_operator {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (B : Set X) (C : Set Y) (hB : MeasurableSet B)
    (e : X → Y) (he : MeasurePreserving e (μ.restrict B) (ν.restrict C))
    (χ : X → ℂ) (hχ : Measurable χ) (M : ℝ≥0)
    (hX : ∀ x ∉ B, χ x = 0) (hBound : ∀ x ∈ B, ‖χ x‖ ≤ M) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ, ‖T‖ ≤ (M : ℝ) ∧
      ∀ u : Lp ℂ 2 ν, T u =ᵐ[μ] fun x => χ x * u (e x) := by
  let f (u : Lp ℂ 2 ν) (x : X) := χ x * u (e x)
  have hπ : Measure.QuasiMeasurePreserving e (μ.restrict B) ν :=
    he.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hF (u : Lp ℂ 2 ν) : ∃ h : MemLp (f u) 2 μ, ‖h.toLp (f u)‖ ≤ (M : ℝ) * ‖u‖ := by
    have hu := (Lp.memLp u).mono_measure (Measure.restrict_le_self (s := C))
    have hU : MemLp (fun x => u (e x)) 2 (μ.restrict B) := hu.comp_measurePreserving he
    have hMeas : AEStronglyMeasurable (f u) (μ.restrict B) :=
      hχ.aestronglyMeasurable.mul hU.aestronglyMeasurable
    have hDom : ∀ᵐ x ∂μ.restrict B, ‖f u x‖₊ ≤ M * ‖u (e x)‖₊ := by
      filter_upwards [ae_restrict_mem hB] with x hx
      have h : ‖f u x‖ ≤ (M : ℝ) * ‖u (e x)‖ := by
        rw [show f u x = χ x * u (e x) from rfl,norm_mul]
        exact mul_le_mul_of_nonneg_right (hBound x hx) (norm_nonneg _)
      exact_mod_cast h
    have hMem := hU.of_nnnorm_le_mul hMeas hDom
    have hInd : B.indicator (f u) = f u := by
      funext x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        simp [f,hX x hx]
    have hFull : MemLp (f u) 2 μ := hInd ▸ (memLp_indicator_iff_restrict hB).mpr hMem
    refine ⟨hFull,?_⟩
    rw [Lp.norm_toLp,← hInd,eLpNorm_indicator_eq_eLpNorm_restrict hB]
    have hL := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hMeas hDom 2
    have hEq : eLpNorm (fun x => u (e x)) 2 (μ.restrict B) = eLpNorm u 2 (ν.restrict C) :=
      eLpNorm_comp_measurePreserving hu.aestronglyMeasurable he
    have hLe : eLpNorm (f u) 2 (μ.restrict B) ≤ (M : ℝ≥0∞) * eLpNorm u 2 ν := by
      apply hL.trans
      rw [hEq]
      change (M : ℝ≥0∞) * eLpNorm u 2 (ν.restrict C) ≤ (M : ℝ≥0∞) * eLpNorm u 2 ν
      exact mul_le_mul_right (eLpNorm_restrict_le _ _ _ _) _
    have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top u)) hLe
    rwa [ENNReal.toReal_mul,ENNReal.coe_toReal,← Lp.norm_def] at hR
  let U (u : Lp ℂ 2 ν) : Lp ℂ 2 μ := (hF u).choose.toLp (f u)
  have hU (u : Lp ℂ 2 ν) : U u =ᵐ[μ] f u := (hF u).choose.coeFn_toLp
  let L : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := U
    map_add' := fun u v => Lp.ext (by
      have hUV := (ae_restrict_iff' hB).mp (hπ.ae (Lp.coeFn_add u v))
      filter_upwards [hU (u+v),hU u,hU v,Lp.coeFn_add (U u) (U v),hUV] with x ha hu hv hAdd hPoint
      rw [ha,hAdd]
      change f (u+v) x = U u x + U v x
      rw [hu,hv]
      by_cases hx : x ∈ B
      · change χ x * (u+v) (e x) = χ x * u (e x) + χ x * v (e x)
        have hEq : (u+v) (e x) = u (e x) + v (e x) := hPoint hx
        rw [hEq,mul_add]
      · simp [f,hX x hx])
    map_smul' := fun a u => Lp.ext (by
      have hAU := (ae_restrict_iff' hB).mp (hπ.ae (Lp.coeFn_smul a u))
      filter_upwards [hU (a • u),hU u,Lp.coeFn_smul a (U u),hAU] with x ha hu hMul hPoint
      change U (a • u) x = (a • U u) x
      rw [ha,hMul]
      change f (a • u) x = a • U u x
      rw [hu]
      by_cases hx : x ∈ B
      · change χ x * (a • u) (e x) = a * (χ x * u (e x))
        have hEq : (a • u) (e x) = a * u (e x) := hPoint hx
        rw [hEq]
        ring
      · simp [f,hX x hx]) }
  have hL (u : Lp ℂ 2 ν) : ‖L u‖ ≤ (M : ℝ) * ‖u‖ := (hF u).choose_spec
  exact ⟨L.mkContinuous M hL,L.mkContinuous_norm_le M.coe_nonneg hL,hU⟩

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- The bounded original surface-to-model cutoff is built from the actual
subgroup quotient. The physical support may be a full exterior ray. -/
theorem exists_original_end_cutoff_operator
    (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (V : Set ℍ) (hOpen : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : ActualPDE.Surface H → ℂ) (hχ : Measurable χ) (M : ℝ≥0)
    (hX : ∀ x ∉ OrbitSurface.projection H '' V, χ x = 0)
    (hBound : ∀ x ∈ OrbitSurface.projection H '' V, ‖χ x‖ ≤ M) :
    ∃ T : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H, ‖T‖ ≤ (M : ℝ) ∧
      ∀ u : ActualPDE.L2Space G, T u =ᵐ[ActualPDE.surfaceArea H]
        fun x => χ x * u (SubgroupLoops.inclusion H G hHG x) :=
  exists_measured_region_cutoff_operator _ _ _ _
    ((OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hOpen).measurableSet
    (SubgroupLoops.inclusion H G hHG) (end_inclusion_measurePreserving H G hHG V hOpen hV hLift)
    χ hχ M hX hBound

end WP.V5.Spectral.SchulzeExact

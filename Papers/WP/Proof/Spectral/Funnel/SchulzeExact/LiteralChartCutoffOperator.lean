import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AffineChartMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCutoffChartLp

/-! The genuine compact chart restriction is a bounded operator from
the original quotient Hilbert space to the normalized measured torus. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

/-- The actual Hilbert cutoff is given by multiplication in a true
physical chart. The Jacobians give an explicit norm uniform in the waist. -/
theorem literal_chart_cutoff_operator (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (B : ℝ) (A : ℝ≥0) (hB : 0 ≤ B) (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : InjOn (OrbitSurface.projection Γ) (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : Measurable η) (hBound : ∀ z ∈ physicalHalfOpenSquare c δ, ‖η z‖ ≤ A) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
    Measure.QuasiMeasurePreserving (q ∘ p) squareTorusMeasure (ActualPDE.surfaceArea Γ) ∧
      ∃ U : ActualPDE.L2Space Γ →L[ℂ] Lp ℂ 2 squareTorusMeasure,
      ‖U‖ ≤ δ⁻¹ * (A : ℝ) * B ∧
      ∀ u : ActualPDE.L2Space Γ, U u =ᵐ[squareTorusMeasure] fun t => η (p t) * u (q (p t)) := by
  let K := physicalHalfOpenSquare c δ
  let q := OrbitSurface.projection Γ ∘ UpperHalfPlane.ofComplex
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let μ := volume.restrict K
  let m := squareTorusMeasure
  let f (u : ActualPDE.L2Space Γ) (z : ℂ) := η z * u (q z)
  let g (u : ActualPDE.L2Space Γ) := f u ∘ p
  have hK := measurableSet_physicalHalfOpenSquare c δ hδ
  have hQ := literal_cutoff_chart_projection_quasiMeasurePreserving Γ hK B hUpper hHeight hInj
  have hP : Measure.QuasiMeasurePreserving p m μ :=
    ((measurePreserving_affinePhysicalSquare c δ hδ).quasiMeasurePreserving.mono_right
      (Measure.smul_absolutelyContinuous)).comp measurePreserving_compactTorusSquareReadout.quasiMeasurePreserving
  have hComp : Measure.QuasiMeasurePreserving (q ∘ p) m (ActualPDE.surfaceArea Γ) := hQ.comp hP
  have hF (u : ActualPDE.L2Space Γ) : ∃ hf : MemLp (f u) 2 μ,
      ‖hf.toLp (f u)‖ ≤ (A : ℝ) * B * ‖u‖ := by
    obtain ⟨hR,hRNorm⟩ := literal_cutoff_chart_flat_lp_bound Γ hK B hB hUpper hHeight hInj
      (fun x => u x) (Lp.memLp u)
    have hDom : ∀ᵐ z ∂μ, ‖f u z‖ ≤ (A : ℝ) * ‖u (q z)‖ := by
      filter_upwards [ae_restrict_mem hK] with z hz
      change ‖η z * u (q z)‖ ≤ (A : ℝ) * ‖u (q z)‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hBound z hz) (norm_nonneg _)
    have hMeas : AEStronglyMeasurable (f u) μ := hη.aestronglyMeasurable.mul hR.aestronglyMeasurable
    have hMem := hR.of_le_mul hMeas hDom
    have hDom' : ∀ᵐ z ∂μ, ‖f u z‖₊ ≤ A * ‖u (q z)‖₊ := by
      filter_upwards [hDom] with z hz
      exact_mod_cast hz
    refine ⟨hMem,?_⟩
    rw [Lp.norm_toLp]
    have hL := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hMeas hDom' 2
    change eLpNorm (f u) 2 μ ≤ (A : ℝ≥0∞) * eLpNorm (fun z => u (q z)) 2 μ at hL
    have hL' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hR.eLpNorm_ne_top) hL
    have hR' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
      hRNorm
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB,← Lp.norm_def] at hR'
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at hL'
    exact hL'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR' A.coe_nonneg)
  have hG (u : ActualPDE.L2Space Γ) : ∃ hg : MemLp (g u) 2 m,
      ‖hg.toLp (g u)‖ ≤ δ⁻¹ * (A : ℝ) * B * ‖u‖ := by
    obtain ⟨hf,hfB⟩ := hF u
    obtain ⟨hc,hcB⟩ := affine_physical_square_l2_norm c δ hδ (f u) hf
    obtain ⟨ht,htB,_⟩ := compact_torus_square_l2_readout (f u ∘ affinePhysicalSquare c δ) hc
    refine ⟨ht,?_⟩
    change ‖ht.toLp ((f u ∘ affinePhysicalSquare c δ) ∘ compactTorusSquareReadout)‖ ≤ _
    rw [htB,hcB]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hfB (inv_nonneg.mpr hδ.le)
  let U (u : ActualPDE.L2Space Γ) := (hG u).choose.toLp (g u)
  have hU (u : ActualPDE.L2Space Γ) : U u =ᵐ[m] g u := (hG u).choose.coeFn_toLp
  let L : ActualPDE.L2Space Γ →ₗ[ℂ] Lp ℂ 2 m := {
    toFun := U
    map_add' := fun u v => Lp.ext (by
      have hUV := hComp.ae (Lp.coeFn_add u v)
      filter_upwards [hU (u + v),hU u,hU v,Lp.coeFn_add (U u) (U v),hUV] with t ha hu hv hs ht
      rw [ha,hs]
      change η (p t) * (u + v) (q (p t)) = U u t + U v t
      change (u + v) (q (p t)) = u (q (p t)) + v (q (p t)) at ht
      rw [ht,hu,hv]
      exact mul_add _ _ _)
    map_smul' := fun a u => Lp.ext (by
      have hAU := hComp.ae (Lp.coeFn_smul a u)
      filter_upwards [hU (a • u),hU u,Lp.coeFn_smul a (U u),hAU] with t ha hu hs ht
      change U (a • u) t = (a • U u) t
      rw [ha,hs]
      change η (p t) * (a • u) (q (p t)) = a • U u t
      change (a • u) (q (p t)) = a • u (q (p t)) at ht
      rw [ht,hu]
      change η (p t) * (a * u (q (p t))) = a * (η (p t) * u (q (p t)))
      ring) }
  let C := δ⁻¹ * (A : ℝ) * B
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) A.coe_nonneg) hB
  have hL (u : ActualPDE.L2Space Γ) : ‖L u‖ ≤ C * ‖u‖ := (hG u).choose_spec
  exact ⟨hComp,L.mkContinuous C hL,L.mkContinuous_norm_le hC hL,hU⟩

end WP.V5.Spectral.SchulzeExact

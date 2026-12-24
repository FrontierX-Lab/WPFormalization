import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedDevelopingAtlasPieceDensity
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedDevelopingAreaLocalLimit

/-! The normalized original developing area of a fixed compact exterior
or collar piece converges in its genuine undeformed real chart. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set Filter MeasureTheory
open scoped ENNReal UpperHalfPlane Topology

local notation "E₂" => ℝ × ℝ

/-- A measurable subpiece of a fixed compact coordinate domain only
needs local developing inverses on that subpiece. -/
theorem actualWPClosedDevelopingAtlasPiece_measure_tendsto_of_local_subpiece
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : OpenPartialHomeomorph X E₂) (F : H × E₂ → E₂)
    {O : Set H} {S K : Set E₂} (hO : IsOpen O) (hO₀ : 0 ∈ O)
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hF : ContDiffOn ℝ 1 F (O ×ˢ S)) (hHeight : ∀ q ∈ O ×ˢ S, 0 < (F q).2)
    (hBase : ∀ x ∈ S, F (0, x) = x)
    (μ : H → Measure X)
    {l : Filter H} (hl : l ≤ 𝓝 0)
    {B : Set E₂} (hB : MeasurableSet B) (hBK : B ⊆ K)
    (hLocal : ∀ᶠ θ in l, ∀ x ∈ B, ∃ U : Set E₂, IsOpen U ∧ x ∈ U ∧ U ⊆ b.target ∩ S ∧
      ∃ e : OpenPartialHomeomorph X ℍ,
        (μ θ).restrict e.source = actualWPHyperbolicDevelopingVolume e ∧
        MapsTo b.symm U e.source ∧
        ∀ y ∈ U, F (θ, y) = ((e (b.symm y)).re, (e (b.symm y)).im)) :
    Tendsto (fun θ => (((μ θ).restrict b.source).map b B).toReal) l
      (𝓝 (∫ x in B, (x.2 ^ 2)⁻¹)) := by
  let J := actualWPClosedDevelopingAreaDensity F
  have hEx : (fun θ : H => ∫ x in B, J (θ, x)) =ᶠ[l]
      (fun θ => (((μ θ).restrict b.source).map b B).toReal) := by
    filter_upwards [hLocal, hl (hO.mem_nhds hO₀)] with θ hLocalθ hθ
    have hOprod : IsOpen (O ×ˢ S) := hO.prod hS
    have hDerivative (x : E₂) (hx : x ∈ S) :
        HasFDerivAt (fun y => F (θ, y)) (actualWPClosedExteriorChartDerivative F (θ, x)) x :=
      ((hF.contDiffAt (hOprod.mem_nhds ⟨hθ, hx⟩)).differentiableAt_one.hasFDerivAt).comp x
        (hasFDerivAt_prodMk_right θ x)
    have hMeasure := actualWPClosedDevelopingAtlasPieceDensity (μ θ) b F θ hDerivative hLocalθ
    have hMeasure' := congrArg (fun ν : Measure E₂ => ν univ) hMeasure
    rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, withDensity_apply _ hB] at hMeasure'
    rw [hMeasure']
    have hJ : ContinuousOn J (O ×ˢ S) := by
      have hL : ContinuousOn (actualWPClosedExteriorChartDerivative F) (O ×ˢ S) :=
        (hF.continuousOn_fderiv_of_isOpen hOprod le_rfl).clm_comp continuousOn_const
      exact (ContinuousLinearMap.continuous_det.comp_continuousOn hL).abs.div
        (hF.continuousOn.snd.pow 2) (fun q hq => pow_ne_zero _ (hHeight q hq).ne')
    have hC : Continuous (fun x : B => J (θ, x.val)) :=
      hJ.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun x => ⟨hθ, hKS (hBK x.property)⟩)
    have hMeas : AEMeasurable (fun x : E₂ => J (θ, x)) ((volume : Measure E₂).restrict B) :=
      aemeasurable_restrict_of_measurable_subtype hB hC.measurable
    have hNonneg : ∀ᵐ x ∂(volume : Measure E₂).restrict B, 0 ≤ J (θ, x) :=
      Filter.Eventually.of_forall (fun x => div_nonneg (abs_nonneg _) (sq_nonneg _))
    exact integral_eq_lintegral_of_nonneg_ae hNonneg hMeas.aestronglyMeasurable
  exact ((actualWPClosedDevelopingAreaDensity_tendsto_integral_of_subset F hO hO₀ hS hK hKS hF
    hHeight hBase hB hBK).mono_left hl).congr' hEx

/-- Area convergence of the actual glued developing measure on a fixed
compact piece. Different local inverses of the common real deformation
are allowed at every parameter. -/
theorem actualWPClosedDevelopingAtlasPiece_measure_tendsto_of_subset
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : OpenPartialHomeomorph X E₂) (F : H × E₂ → E₂)
    {O : Set H} {S K : Set E₂} (hO : IsOpen O) (hO₀ : 0 ∈ O)
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hF : ContDiffOn ℝ 1 F (O ×ˢ S)) (hHeight : ∀ q ∈ O ×ˢ S, 0 < (F q).2)
    (hBase : ∀ x ∈ S, F (0, x) = x)
    (μ : H → Measure X)
    {l : Filter H} (hl : l ≤ 𝓝 0)
    (hLocal : ∀ᶠ θ in l, ∀ x ∈ K, ∃ U : Set E₂, IsOpen U ∧ x ∈ U ∧ U ⊆ b.target ∩ S ∧
      ∃ e : OpenPartialHomeomorph X ℍ,
        (μ θ).restrict e.source = actualWPHyperbolicDevelopingVolume e ∧
        MapsTo b.symm U e.source ∧
        ∀ y ∈ U, F (θ, y) = ((e (b.symm y)).re, (e (b.symm y)).im)) :
    ∀ {B : Set E₂}, MeasurableSet B → B ⊆ K →
      Tendsto (fun θ => (((μ θ).restrict b.source).map b B).toReal) l
        (𝓝 (∫ x in B, (x.2 ^ 2)⁻¹)) := by
  intro B hB hBK
  exact actualWPClosedDevelopingAtlasPiece_measure_tendsto_of_local_subpiece b F hO hO₀
    hS hK hKS hF hHeight hBase μ hl hB hBK
      (hLocal.mono fun _ h x hx => h x (hBK hx))

/-- Area convergence on the whole fixed compact piece. -/
theorem actualWPClosedDevelopingAtlasPiece_measure_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : OpenPartialHomeomorph X E₂) (F : H × E₂ → E₂)
    {O : Set H} {S K : Set E₂} (hO : IsOpen O) (hO₀ : 0 ∈ O)
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hF : ContDiffOn ℝ 1 F (O ×ˢ S)) (hHeight : ∀ q ∈ O ×ˢ S, 0 < (F q).2)
    (hBase : ∀ x ∈ S, F (0, x) = x)
    (μ : H → Measure X)
    {l : Filter H} (hl : l ≤ 𝓝 0)
    (hLocal : ∀ᶠ θ in l, ∀ x ∈ K, ∃ U : Set E₂, IsOpen U ∧ x ∈ U ∧ U ⊆ b.target ∩ S ∧
      ∃ e : OpenPartialHomeomorph X ℍ,
        (μ θ).restrict e.source = actualWPHyperbolicDevelopingVolume e ∧
        MapsTo b.symm U e.source ∧
        ∀ y ∈ U, F (θ, y) = ((e (b.symm y)).re, (e (b.symm y)).im)) :
    Tendsto (fun θ => (((μ θ).restrict b.source).map b K).toReal) l
      (𝓝 (∫ x in K, (x.2 ^ 2)⁻¹)) :=
  actualWPClosedDevelopingAtlasPiece_measure_tendsto_of_subset b F hO hO₀ hS hK hKS hF hHeight
    hBase μ hl hLocal hK.isClosed.measurableSet subset_rfl

end WP.V5.GenuineChildCut

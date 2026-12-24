import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactPhysicalTraceReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenPartitionTrace

/-! Finite true compact chart localizers recover the original whole
compact contribution and its share of the actual small eigenmode. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators NNReal InnerProductSpace ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

set_option maxHeartbeats 950000 in
-- Both real and complex integrals are on the actual original surface and domain.
/-- Finite original weighted charts add to the compact physical Green
diagonal and count the original compact eigenmode mass once. -/
theorem original_compact_physical_green_trace_finite_recombine
    {ι : Type*} [Fintype ι] (s : ℝ≥0) (r w : ℝ) (d : ℂ)
    (hKernel : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel (sourceGroup s)
      (originalInitialGreenDifferenceProfile r w d))))
    (core : ActualPDE.Surface (sourceGroup s) → ℝ)
    (g : ι → ActualPDE.Surface (sourceGroup s) → ℂ)
    (hg : ∀ i, Continuous (g i)) (hgK : ∀ i, HasCompactSupport (g i))
    (hSum : ∀ q, (∑ i, g i q) = ((core q ^ 2 : ℝ) : ℂ))
    (u : normalSourceHilbert literalNormalSourceFamily s) (L : ι → ℂ)
    (hRead :
      let Γ := sourceGroup s
      let D := OrbitSurface.fundamentalDomain Γ
      let π := OrbitSurface.projection Γ
      let K := orbitRegularizedGreenDifferenceKernel Γ (originalInitialGreenDifferenceProfile r w d)
      let pole (v : ℝ) := ((modelEnergy s.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
      ∀ i, (∫ x in D, g i (π x) * K (π x) (π x)) = L i +
        (pole r - pole w) * (∫ x in D, g i (π x) * (conj (u (π x)) * u (π x)))) :
    let Γ := sourceGroup s
    let D := OrbitSurface.fundamentalDomain Γ
    let π := OrbitSurface.projection Γ
    let K := orbitRegularizedGreenDifferenceKernel Γ (originalInitialGreenDifferenceProfile r w d)
    let J (x : ℍ) := ((core (π x) ^ 2 : ℝ) : ℂ) * K (π x) (π x)
    let m := ∫ x in D, core (π x) ^ 2 * ‖u (π x)‖ ^ 2
    let pole (v : ℝ) := ((modelEnergy s.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
    IntegrableOn J D ∧ (∫ x in D, J x) = (∑ i, L i) + (m : ℂ) * (pole r - pole w) := by
  classical
  let Γ := sourceGroup s
  let Q := ActualPDE.Surface Γ
  let D := OrbitSurface.fundamentalDomain Γ
  let π := OrbitSurface.projection Γ
  let K := orbitRegularizedGreenDifferenceKernel Γ (originalInitialGreenDifferenceProfile r w d)
  let f (q : Q) := K q q
  let e (q : Q) := conj (u q) * u q
  let μ := ActualPDE.surfaceArea Γ
  let ν := (volume : Measure ℍ).restrict D
  let pole (v : ℝ) := ((modelEnergy s.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
  let m := ∫ x, core (π x) ^ 2 * ‖u (π x)‖ ^ 2 ∂ν
  let J (x : ℍ) := ((core (π x) ^ 2 : ℝ) : ℂ) * f (π x)
  let G i (x : ℍ) := g i (π x) * f (π x)
  let E i (x : ℍ) := g i (π x) * e (π x)
  have hπ : MeasurePreserving π ν μ :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  have hf : Continuous f := hKernel.comp (continuous_id.prodMk continuous_id)
  have hIG (i : ι) : Integrable (G i) ν :=
    hπ.integrable_comp_of_integrable
      (((hg i).mul hf).integrable_of_hasCompactSupport (hgK i).mul_right)
  have heEq (q : Q) : e q = (‖u q‖ ^ 2 : ℝ) := by
    dsimp only [e]
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hIe : Integrable e μ := by
    have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u
    apply h.congr
    apply ae_of_all
    intro q
    change inner ℂ (u q) (u q) = conj (u q) * u q
    rw [RCLike.inner_apply]
    exact mul_comm _ _
  have hIE (i : ι) : Integrable (E i) ν := by
    obtain ⟨M,hM⟩ := ((hgK i).image (hg i).norm).bddAbove
    have hB (q : Q) : ‖g i q‖ ≤ max M 0 := by
      by_cases h : q ∈ tsupport (g i)
      · exact (hM ⟨q,h,rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
        exact le_max_right _ _
    exact hπ.integrable_comp_of_integrable (hIe.bdd_mul (hg i).aestronglyMeasurable
      (ae_of_all _ hB))
  have hJ (x : ℍ) : J x = ∑ i, G i x := by
    simp only [G,← Finset.sum_mul,hSum,J]
  have hMass : (∑ i, ∫ x, E i x ∂ν) = (m : ℂ) := by
    rw [← integral_finsetSum _ (fun i _ => hIE i),← integral_complex_ofReal]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change (∑ i, g i (π x) * e (π x)) = Complex.ofReal (core (π x) ^ 2 * ‖u (π x)‖ ^ 2)
    rw [← Finset.sum_mul,hSum,heEq,Complex.ofReal_mul]
  change Integrable J ν ∧ (∫ x, J x ∂ν) = (∑ i, L i) + (m : ℂ) * (pole r - pole w)
  rw [show J = fun x => ∑ i, G i x from funext hJ]
  refine ⟨integrable_finsetSum _ (fun i _ => hIG i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hIG i)]
  change (∑ i, ∫ x, G i x ∂ν) = _
  calc
    _ = ∑ i, (L i + (pole r - pole w) * ∫ x, E i x ∂ν) :=
      Finset.sum_congr rfl (fun i _ => hRead i)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hMass,mul_comm (pole r - pole w)]

end WP.V5.Spectral.SchulzeExact

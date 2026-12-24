import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualChartTraceMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenPairing
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedGreenUniformTails

/-! Reciprocal density in the genuine chart adjoints changes the original
resolvent pairing into its exact normalized Fourier square pairing. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane InnerProductSpace ENNReal ComplexConjugate
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "π" => OrbitSurface.projection l.group
local notation "D" => dirichletCell l.group UpperHalfPlane.I

/-- The signed real resolvent matrix with the true compact chart-adjoint
densities is the two-variable original Green kernel on the normalized square. -/
theorem actual_regularized_green_inner_normalized_square
    (s w : ℝ) (hs : 1 < s) (hw : 1 < w) (d : ℂ)
    (hKernel : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel l.group
      (Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
        freeHyperbolicGreenProfile (w : ℂ) r) 0 d))))
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn π (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 qArea) (hV : MemLp v 2 qArea)
    (gU gV : ℂ → ℂ)
    (hOffU : let q := π ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare c δ, u x = 0)
    (hOffV : let q := π ∘ UpperHalfPlane.ofComplex
      ∀ x ∉ q '' physicalHalfOpenSquare c δ, v x = 0)
    (hReadU : let q := π ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        u (q z) = (((δ ^ 2)⁻¹ * z.im ^ 2 : ℝ) : ℂ) * gU z)
    (hReadV : let q := π ∘ UpperHalfPlane.ofComplex
      ∀ z ∈ physicalHalfOpenSquare c δ,
        v (q z) = (((δ ^ 2)⁻¹ * z.im ^ 2 : ℝ) : ℂ) * gV z) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := π ∘ UpperHalfPlane.ofComplex
    let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
      freeHyperbolicGreenProfile (w : ℂ) r) 0 d
    let k := orbitRegularizedGreenDifferenceKernel l.group P
    inner ℂ (hV.toLp v) (originalGreenSphericalOperator Γ l s hs (hU.toLp u) -
        originalGreenSphericalOperator Γ l w hw (hU.toLp u)) =
      ∫ t, conj (gV (p t)) *
        (∫ a, k (q (p t)) (q (p a)) * gU (p a) ∂squareTorusMeasure) ∂squareTorusMeasure := by
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := π ∘ UpperHalfPlane.ofComplex
  let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
    freeHyperbolicGreenProfile (w : ℂ) r) 0 d
  let k := orbitRegularizedGreenDifferenceKernel l.group P
  let A (x : Q) := ∫ y, k x y * u y ∂qArea
  have hK : Continuous (Function.uncurry k) := hKernel
  have hAD (x : Q) :
      (∫ y in D, k x (π y) * u (π y)) = A x := by
    have hπ : MeasurePreserving π (volume.restrict D) qArea :=
      ⟨OrbitSurface.measurable_projection l.group,
        (OrbitSurface.area_eq_map_restrict l.group
          (isFundamentalDomain_dirichletCell l.group UpperHalfPlane.I)).symm⟩
    change _ = ∫ y, k x y * u y ∂qArea
    rw [← hπ.map_eq]
    exact (integral_map hπ.measurable.aemeasurable
      ((hK.comp (continuous_const.prodMk continuous_id)).mul hu).aestronglyMeasurable).symm
  have hAK (x : Q) : A x = ∫ y in tsupport u, k x y * u y ∂qArea := by
    rw [← integral_indicator hcu.isClosed.measurableSet]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    by_cases hy : y ∈ tsupport u
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      change k x y * u y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  have hKC : Continuous (fun xy : Q × Q => k xy.1 xy.2 * u xy.2) :=
    hK.mul (hu.comp continuous_snd)
  have hA : Continuous A := (continuous_parametric_integral_of_continuous hKC hcu).congr
    (fun x => (hAK x).symm)
  have hAT (x : Q) :
      A x = ∫ a, k x (q (p a)) * gU (p a) ∂squareTorusMeasure := by
    exact actual_physical_square_integral_of_reciprocal_density l.group c δ hδ hUpper hInj
      (fun y => k x y * u y) ((hK.comp (continuous_const.prodMk continuous_id)).mul hu).measurable
      (fun z => k x (q z) * gU z)
      (fun y hy => by rw [hOffU y hy,mul_zero])
      (fun z hz => by rw [hReadU z hz]; ring)
  obtain ⟨M,hM⟩ := (hcu.image hu.norm).bddAbove
  have hBound (x : Q) : ‖u x‖ ≤ max M 0 := by
    by_cases hx : x ∈ tsupport u
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · simpa only [image_eq_zero_of_notMem_tsupport hx,norm_zero] using le_max_right M 0
  change _ = ∫ t, conj (gV (p t)) *
    (∫ a, k (q (p t)) (q (p a)) * gU (p a) ∂squareTorusMeasure) ∂squareTorusMeasure
  rw [actual_regularized_green_inner_dirichlet Γ l s w hs hw d u v hu hv hcu hcv hU hV _
    hBound]
  change (∫ x, inner ℂ (v x) (∫ y in D, k x (π y) * u (π y)) ∂qArea) = _
  simp_rw [hAD,RCLike.inner_apply]
  have hOuter := actual_physical_square_integral_of_reciprocal_density l.group c δ hδ hUpper hInj
    (fun x => A x * conj (v x)) (hA.mul (Complex.continuous_conj.comp hv)).measurable
    (fun z => A (q z) * conj (gV z))
    (fun x hx => by rw [hOffV x hx,map_zero,mul_zero])
    (fun z hz => by
      rw [hReadV z hz,map_mul,Complex.conj_ofReal]
      ring)
  calc
    _ = ∫ t, A (q (p t)) * conj (gV (p t)) ∂squareTorusMeasure := hOuter
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      change A (q (p t)) * conj (gV (p t)) = conj (gV (p t)) *
        (∫ a, k (q (p t)) (q (p a)) * gU (p a) ∂squareTorusMeasure)
      rw [hAT,mul_comm]

end WP.V5.Spectral.SchulzeExact

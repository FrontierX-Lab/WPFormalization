import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalChartFourierProfiles
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenSquarePairing
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalContinuousWeightOperator

/-! Exact physical matrix entries of the original real signed resolvent
with a continuous chart weight. The measured torus cutoff is the one
used in the analytic reduced trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set UnitAddTorus
open scoped MatrixGroups UpperHalfPlane InnerProductSpace NNReal ContDiff ENNReal ComplexConjugate
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

local instance normalMatrixHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Square := UnitAddTorus (Fin 2)

private abbrev SquareL2 := Lp ℂ 2 squareTorusMeasure

private theorem normal_compact_green_test_square_readout
    (s : ℝ≥0) (c : ℂ) (δ : ℝ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hInj : InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (C : Set ℂ) (hC : C ⊆ physicalHalfOpenSquare c δ)
    (g : ℂ → ℂ) (hZero : ∀ z ∉ C, g z = 0) (f : ℍ → ℂ)
    (hFactor : ∀ x : ℍ, f x = (((δ ^ 2)⁻¹ * x.im ^ 2 : ℝ) : ℂ) * g x)
    (u : NormalCompactGreenTest s (UpperHalfPlane.coe ⁻¹' C) f) :
    let S := physicalHalfOpenSquare c δ
    let q := OrbitSurface.projection (sourceGroup s) ∘ UpperHalfPlane.ofComplex
    (∀ x ∉ q '' S, u.value x = 0) ∧
      ∀ z ∈ S, u.value (q z) = (((δ ^ 2)⁻¹ * z.im ^ 2 : ℝ) : ℂ) * g z := by
  let S := physicalHalfOpenSquare c δ
  let π := OrbitSurface.projection (sourceGroup s)
  let q := π ∘ UpperHalfPlane.ofComplex
  have hSub : π '' (UpperHalfPlane.coe ⁻¹' C) ⊆ q '' S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(x : ℂ),hC hx,by simp [q,Function.comp_apply]⟩
  refine ⟨fun x hx => u.zero_off_chart x (fun h => hx (hSub h)),?_⟩
  intro z hz
  let x : ℍ := UpperHalfPlane.ofComplex z
  have hX : (x : ℂ) = z :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hUpper hz))
  change u.value (π x) = _
  by_cases h : z ∈ C
  · have hx : x ∈ UpperHalfPlane.coe ⁻¹' C := by simpa only [mem_preimage,hX] using h
    have he := (u.readout x hx).trans (hFactor x)
    change u.value (π x) = (((δ ^ 2)⁻¹ * (x : ℂ).im ^ 2 : ℝ) : ℂ) * g (x : ℂ) at he
    simpa only [hX] using he
  · have hOff : π x ∉ π '' (UpperHalfPlane.coe ⁻¹' C) := by
      rintro ⟨y,hy,hπ⟩
      have hxS : x ∈ UpperHalfPlane.coe ⁻¹' S := by
        simpa only [mem_preimage,hX] using hz
      have hyS : y ∈ UpperHalfPlane.coe ⁻¹' S := hC hy
      have hyx := congrArg UpperHalfPlane.coe (hInj hyS hxS hπ)
      rw [hX] at hyx
      exact h (hyx ▸ hy)
    rw [u.zero_off_chart _ hOff,hZero _ h,mul_zero]

set_option maxHeartbeats 1100000 in
-- Elaborating the exact adjoints uses the original quotient at the selected waist.
/-- The original weighted chart matrix is the normalized torus integral
of the literal signed Green kernel and the two Fourier basis functions. -/
theorem actual_original_weighted_fourier_green_matrix
    (T : Set ℝ≥0) (t : T) (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (d : ℂ)
    (hKernel : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel (sourceGroup t)
      (Function.update (fun y : ℝ => freeHyperbolicGreenProfile (r : ℂ) y -
        freeHyperbolicGreenProfile (w : ℂ) y) 0 d))))
    (c : ℂ) (δ : ℝ) (hδ : 0 < δ) (B : ℝ)
    (O : Set ℂ) (hO : IsOpen O) (hOS : O ⊆ physicalHalfOpenSquare c δ)
    (hUpper : physicalHalfOpenSquare c δ ⊆ ActualPDE.upperHalfPlaneSet)
    (hHeight : ∀ z ∈ physicalHalfOpenSquare c δ, z.im ≤ B)
    (hInj : ∀ s : T, InjOn (OrbitSurface.projection (sourceGroup s))
      (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ))
    (η : ℂ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηO : tsupport η ⊆ O)
    (U : ∀ s : T, normalSourceHilbert literalNormalSourceFamily s →L[ℂ] SquareL2)
    (hU : let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
      ∀ (s : T) (u : normalSourceHilbert literalNormalSourceFamily s),
        U s u =ᵐ[squareTorusMeasure] fun a => η (p a) *
          u (OrbitSurface.projection (sourceGroup s) (UpperHalfPlane.ofComplex (p a))))
    (W : C(Square, ℂ)) (ψ : ℂ → ℂ) (hψ : Continuous ψ)
    (hW : W =ᵐ[squareTorusMeasure] ψ ∘ affinePhysicalSquare c δ ∘ compactTorusSquareReadout)
    (i j : Fin 2 → ℤ) :
    let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
    let q := OrbitSurface.projection (sourceGroup t) ∘ UpperHalfPlane.ofComplex
    let P := Function.update (fun y : ℝ => freeHyperbolicGreenProfile (r : ℂ) y -
      freeHyperbolicGreenProfile (w : ℂ) y) 0 d
    let k := orbitRegularizedGreenDifferenceKernel (sourceGroup t) P
    let e := mFourierBasis (d := Fin 2)
    let X := physicalContinuousWeightOperator squareTorusMeasure W
    inner ℂ (e i) (X (U t
      (literalSourceSphericalGreen t r hr ((U t).adjoint (e j)) -
        literalSourceSphericalGreen t w hw ((U t).adjoint (e j))))) =
      ∫ a, conj (e i a) * (∫ b, (W a * η (p a) * k (q (p a)) (q (p b)) *
        conj (η (p b))) * e j b ∂squareTorusMeasure) ∂squareTorusMeasure := by
  let Γ := literalSourceSurfaceGroup t
  let l := literalSourceSurfaceSL2Lift t
  let : DiscreteTopology l.group := literalNormalSourceFamily.discrete t
  let : IsCancelSMul l.group ℍ := literalNormalSourceFamily.free t
  let p := affinePhysicalSquare c δ ∘ compactTorusSquareReadout
  let q := OrbitSurface.projection (sourceGroup t) ∘ UpperHalfPlane.ofComplex
  let P := Function.update (fun y : ℝ => freeHyperbolicGreenProfile (r : ℂ) y -
    freeHyperbolicGreenProfile (w : ℂ) y) 0 d
  let k := orbitRegularizedGreenDifferenceKernel (sourceGroup t) P
  let e := mFourierBasis (d := Fin 2)
  let φ (n : Fin 2 → ℤ) := affinePhysicalFourierProfile c δ n
  let X := physicalContinuousWeightOperator squareTorusMeasure W
  let Wc : C(Square, ℂ) := ⟨fun x => conj (W x),Complex.continuous_conj.comp W.continuous⟩
  let v₁ := physicalContinuousWeightOperator squareTorusMeasure Wc (e i)
  let ψ₁ (z : ℂ) := conj (ψ z) * φ i z
  have hψ₁ : Continuous ψ₁ :=
    (Complex.continuous_conj.comp hψ).mul (contDiff_affinePhysicalFourierProfile c δ i).continuous
  have hFourier (n : Fin 2 → ℤ) : e n =ᵐ[squareTorusMeasure] φ n ∘ p :=
    squareFourierBasis_ae_affinePhysicalProfile c δ hδ n
  have hV₁ : v₁ =ᵐ[squareTorusMeasure] ψ₁ ∘ p := by
    filter_upwards [physicalContinuousWeightOperator_readout squareTorusMeasure Wc (e i),
      hW,hFourier i] with a hv ha hi
    change v₁ a = ψ₁ (p a)
    change v₁ a = conj (W a) * e i a at hv
    rw [hv,ha,hi]
    rfl
  have hWeightInner (v : SquareL2) : inner ℂ (e i) (X v) = inner ℂ v₁ v := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalContinuousWeightOperator_readout squareTorusMeasure W v,
      physicalContinuousWeightOperator_readout squareTorusMeasure Wc (e i)] with a ha hb
    change inner ℂ (e i a) (X v a) = inner ℂ (v₁ a) (v a)
    change v₁ a = conj (W a) * e i a at hb
    rw [ha,hb,RCLike.inner_apply,RCLike.inner_apply,map_mul,Complex.conj_conj]
    ring
  obtain ⟨_,_,_,u,hu⟩ := exists_actual_normal_chart_adjoint_physical_profile T c δ hδ B
    O hO hOS hUpper hHeight hInj η (φ j) hη (contDiff_affinePhysicalFourierProfile c δ j).continuous
    hηc hηO U (e j) hU (hFourier j)
  obtain ⟨_,_,_,v,hv⟩ := exists_actual_normal_chart_adjoint_physical_profile T c δ hδ B
    O hO hOS hUpper hHeight hInj η ψ₁ hη hψ₁ hηc hηO U v₁ hU hV₁
  let gU (z : ℂ) := conj (η z) * φ j z
  let gV (z : ℂ) := conj (η z) * ψ₁ z
  have hZero (φ₀ : ℂ → ℂ) (z : ℂ) (hz : z ∉ tsupport η) : conj (η z) * φ₀ z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hz,map_zero,zero_mul]
  obtain ⟨hOffU,hReadU⟩ := normal_compact_green_test_square_readout t c δ hUpper (hInj t)
    (tsupport η) (hηO.trans hOS) gU (hZero (φ j)) _
    (fun x => by dsimp only [gU]; ring) (u t)
  obtain ⟨hOffV,hReadV⟩ := normal_compact_green_test_square_readout t c δ hUpper (hInj t)
    (tsupport η) (hηO.trans hOS) gV (hZero ψ₁) _
    (fun x => by dsimp only [gV]; ring) (v t)
  have hPair := actual_regularized_green_inner_normalized_square Γ l r w hr hw d hKernel
    c δ hδ hUpper (hInj t) (u t).value (v t).value
    (u t).continuous_value (v t).continuous_value
    (u t).compactSupport_value (v t).compactSupport_value (u t).memLp (v t).memLp
    gU gV hOffU hOffV hReadU hReadV
  change inner ℂ (e i) (X (U t
    (literalSourceSphericalGreen t r hr ((U t).adjoint (e j)) -
      literalSourceSphericalGreen t w hw ((U t).adjoint (e j))))) = _
  rw [hWeightInner,← ContinuousLinearMap.adjoint_inner_left,hv t,hu t]
  change inner ℂ ((v t).memLp.toLp (v t).value)
    (originalGreenSphericalOperator Γ l r hr ((u t).memLp.toLp (u t).value) -
      originalGreenSphericalOperator Γ l w hw ((u t).memLp.toLp (u t).value)) = _
  rw [hPair]
  apply integral_congr_ae
  filter_upwards [hW,hFourier i] with a ha hi
  have hRow :
      (∫ b, (W a * η (p a) * k (q (p a)) (q (p b)) * conj (η (p b))) * e j b
        ∂squareTorusMeasure) =
        (W a * η (p a)) * ∫ b, k (q (p a)) (q (p b)) * gU (p b) ∂squareTorusMeasure := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hFourier j] with b hb
    change _ = (W a * η (p a)) * (k (q (p a)) (q (p b)) * gU (p b))
    rw [hb]
    dsimp only [gU,Function.comp_apply]
    ring
  change conj (gV (p a)) * (∫ b, k (q (p a)) (q (p b)) * gU (p b) ∂squareTorusMeasure) =
    conj (e i a) * (∫ b, (W a * η (p a) * k (q (p a)) (q (p b)) *
      conj (η (p b))) * e j b ∂squareTorusMeasure)
  change W a = ψ (p a) at ha
  rw [hRow,ha,hi]
  simp only [gV,ψ₁,Function.comp_apply,map_mul,Complex.conj_conj]
  ring

end WP.V5.Spectral.SchulzeExact

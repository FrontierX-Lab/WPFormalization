import Papers.WP.Proof.Spectral.OriginalWeakForm.OriginalWeakDeckCovector
import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualCompactDifferentialSupport

/-! Finite local differentiation of the genuine deck cutoff partition.
It cancels the correction from multiplying a weak gradient by the cutoff. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators ComplexConjugate

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.FilledWeightCocycle

/-- Normalized derivative of a function in the original real plane. -/
def normalizedPlaneDerivative (f : Plane → ℂ) : ℍ → GradientPair :=
  normalizedWeakGradient (fun p => fderiv ℝ f p (1, 0)) (fun p => fderiv ℝ f p (0, 1))

theorem normalizedPlaneDerivative_eq {f g : Plane → ℂ} (z : ℍ)
    (h : f =ᶠ[𝓝 (planeCoordinates z)] g) :
    normalizedPlaneDerivative f z = normalizedPlaneDerivative g z := by
  simp only [normalizedPlaneDerivative, normalizedWeakGradient, h.fderiv_eq]

@[simp]
theorem normalizedPlaneDerivative_const (c : ℂ) (z : ℍ) :
    normalizedPlaneDerivative (fun _ => c) z = 0 := by
  unfold normalizedPlaneDerivative normalizedWeakGradient
  ext j
  fin_cases j <;> simp

private theorem coordinateCotangent_of_linear (D : Plane →L[ℝ] ℂ) (v : Plane) :
    coordinateCotangent (D (1, 0)) (D (0, 1)) v = D v := by
  have h : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    ext <;> simp
  rw [coordinateCotangent_apply]
  exact (calc
    D v = D (v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane)) := congrArg D h
    _ = _ := by rw [map_add, map_smul, map_smul]).symm

/-- The ordinary chain rule for the same normalized cotangent map. -/
theorem deckCotangent_normalizedPlaneDerivative (A : SL(2, ℝ)) (f : Plane → ℂ) (z : ℍ)
    (hf : DifferentiableAt ℝ f (planeCoordinates (A • z))) :
    deckCotangent A z (normalizedPlaneDerivative f (A • z)) =
      normalizedPlaneDerivative (f ∘ moebiusPlane A) z := by
  unfold normalizedPlaneDerivative
  rw [deckCotangent_normalizedWeakGradient]
  have hD := (hasFDerivAt_moebiusPlane A z).differentiableAt.hasFDerivAt
  change HasFDerivAt (moebiusPlane A) (fderiv ℝ (moebiusPlane A) (planeCoordinates z))
    (planeCoordinates z) at hD
  have hMz : moebiusPlane A (planeCoordinates z) = planeCoordinates (A • z) := moebiusPlane_actual A z
  rw [← hMz] at hf
  have hDeriv := (hf.hasFDerivAt.comp (planeCoordinates z) hD).fderiv
  simp only [normalizedWeakGradient, moebiusWeakGradientX, moebiusWeakGradientY, inv_inv,
    coordinateCotangent_of_linear, hDeriv, ContinuousLinearMap.comp_apply]

theorem normalizedPlaneDerivative_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Plane → ℂ)
    (z : ℍ) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) (planeCoordinates z)) :
    normalizedPlaneDerivative (fun p => ∑ i ∈ s, f i p) z =
      ∑ i ∈ s, normalizedPlaneDerivative (f i) z := by
  unfold normalizedPlaneDerivative normalizedWeakGradient
  dsimp only
  simp_rw [fderiv_fun_sum hf]
  apply PiLp.ext
  intro j
  rw [show (∑ i ∈ s, pair (z.im • fderiv ℝ (f i) (planeCoordinates z) (1, 0))
      (z.im • fderiv ℝ (f i) (planeCoordinates z) (0, 1))) j =
      ∑ i ∈ s, (pair (z.im • fderiv ℝ (f i) (planeCoordinates z) (1, 0))
      (z.im • fderiv ℝ (f i) (planeCoordinates z) (0, 1))) j from
    map_sum (PiLp.projₗ (𝕜 := ℂ) (β := fun _ : Fin 2 => ℂ) 2 j) _ s]
  fin_cases j <;> simp [pair, Finset.smul_sum]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem complex_mobius_deck (γ : Γ) (z : ℍ) :
    mobiusComplex (γ : SL(2,ℝ)) (z : ℂ) = ((γ • z : ℍ) : ℂ) := by
  simp only [mobiusComplex, UpperHalfPlane.ofComplex_apply]
  rfl

/-- The same real quotient partition, cast as a complex function on the
actual coordinate plane. -/
def planeCutoff (χ : ℂ → ℝ) : Plane → ℂ := fun p => (χ (Complex.equivRealProdCLM.symm p) : ℂ)

theorem contDiff_planeCutoff (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) :
    ContDiff ℝ (⊤ : ℕ∞) (planeCutoff χ) :=
  Complex.ofRealCLM.contDiff.comp (hχ.comp Complex.equivRealProdCLM.symm.contDiff)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem planeCutoff_at_deck (χ : ℂ → ℝ) (γ : Γ) (z : ℍ) :
    planeCutoff χ (moebiusPlane (γ : SL(2,ℝ)) (planeCoordinates z)) =
      (χ (mobiusComplex (γ : SL(2,ℝ)) (z : ℂ)) : ℂ) := by
  rw [show moebiusPlane (γ : SL(2,ℝ)) (planeCoordinates z) = planeCoordinates (γ • z) from
    moebiusPlane_actual _ z, complex_mobius_deck Γ γ z]
  rfl

omit [IsCancelSMul Γ ℍ] in
set_option maxHeartbeats 1200000 in
/-- Above the open quotient ball, the finite sum of translated cutoff values
is one and the finite sum of their pulled-back normalized derivatives is zero. -/
theorem original_cutoff_sum_derivative (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (o z : ℍ) (R : ℝ)
    (hBound : ∀ w : ℍ, χ (w : ℂ) ≠ 0 → dist o w ≤ R + 1)
    (hOne : ∀ w : ℍ, dist (OrbitSurface.projection Γ w) (OrbitSurface.projection Γ o) ≤ R →
      orbitPeriodized Γ χ (w : ℂ) = 1)
    (hz : dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) < R) :
    ∃ s : Finset Γ,
      (∀ γ ∉ s, χ ((γ • z : ℍ) : ℂ) = 0 ∧ normalizedPlaneDerivative (planeCutoff χ) (γ • z) = 0) ∧
      (∑ γ ∈ s, χ ((γ • z : ℍ) : ℂ)) = 1 ∧
      (∑ γ ∈ s, deckCotangent (γ : SL(2,ℝ)) z
        (normalizedPlaneDerivative (planeCutoff χ) (γ • z))) = 0 := by
  classical
  obtain ⟨s,hs⟩ := orbitPeriodized_eventually_finite Γ χ hBound z
  let T (γ : Γ) := planeCutoff χ ∘ moebiusPlane (γ : SL(2,ℝ))
  let E := Complex.equivRealProdCLM.symm
  have hE : Tendsto E (𝓝 (planeCoordinates z)) (𝓝 (z : ℂ)) := E.continuous.tendsto _
  have hU : (∀ᶠ p in 𝓝 (planeCoordinates z), p ∈ upperPlane) :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds z.im_pos
  have hOutside : ∀ γ ∉ s, T γ =ᶠ[𝓝 (planeCoordinates z)] fun _ => (0 : ℂ) := by
    intro γ hγ
    filter_upwards [hE.eventually hs, hU] with p hp hpU
    let w := pointAtPlane p
    have he : planeCoordinates w = p := pointAtPlane_of_upper hpU
    rw [← he, show T γ (planeCoordinates w) = _ from planeCutoff_at_deck Γ χ γ w]
    have hEq : (w : ℂ) = E p := congrArg E he
    rw [hEq]
    exact_mod_cast hp γ hγ
  have hNear : ∀ᶠ w in 𝓝 (z : ℂ), ∃ p : ℍ, (p : ℂ) = w ∧
      dist (OrbitSurface.projection Γ p) (OrbitSurface.projection Γ o) < R := by
    let B := OrbitSurface.projection Γ ⁻¹' ball (OrbitSurface.projection Γ o) R
    have hB : IsOpen B := isOpen_ball.preimage (OrbitSurface.continuous_projection Γ)
    have hb : IsOpen (((↑) : ℍ → ℂ) '' B) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hB
    filter_upwards [hb.mem_nhds ⟨z,hz,rfl⟩] with w hw
    obtain ⟨p,hp,rfl⟩ := hw
    exact ⟨p,rfl,hp⟩
  have hSum : (fun p => ∑ γ ∈ s, T γ p) =ᶠ[𝓝 (planeCoordinates z)] fun _ => (1 : ℂ) := by
    filter_upwards [hE.eventually hs, hE.eventually hNear] with p hp ⟨w,hw,hRw⟩
    have he : planeCoordinates w = p := Complex.equivRealProdCLM.symm.injective hw
    rw [← he]
    simp only [T, Function.comp_apply, planeCutoff_at_deck, ← Complex.ofReal_sum]
    have hv := hOne w hRw.le
    rw [orbitPeriodized, tsum_eq_sum (fun γ hγ => by simpa only [← hw] using hp γ hγ)] at hv
    rw [hv, Complex.ofReal_one]
  have hDifferentiable (γ : Γ) : DifferentiableAt ℝ (T γ) (planeCoordinates z) :=
    ((contDiff_planeCutoff χ hχ).differentiable (by simp)).differentiableAt.comp _
      (hasFDerivAt_moebiusPlane _ z).differentiableAt
  have hTransform (γ : Γ) : deckCotangent (γ : SL(2,ℝ)) z
      (normalizedPlaneDerivative (planeCutoff χ) (γ • z)) = normalizedPlaneDerivative (T γ) z :=
    deckCotangent_normalizedPlaneDerivative (γ : SL(2,ℝ)) (planeCutoff χ) z
      ((contDiff_planeCutoff χ hχ).differentiable (by simp)).differentiableAt
  refine ⟨s, fun γ hγ => ?_, ?_, ?_⟩
  · have h0 := hs.self_of_nhds γ hγ
    rw [complex_mobius_deck Γ γ z] at h0
    refine ⟨h0, (deckCotangent (γ : SL(2,ℝ)) z).injective ?_⟩
    rw [hTransform γ, normalizedPlaneDerivative_eq z (hOutside γ hγ), normalizedPlaneDerivative_const, map_zero]
  · have h := hSum.self_of_nhds
    simp only [T, Function.comp_apply, planeCutoff_at_deck, complex_mobius_deck Γ, ← Complex.ofReal_sum] at h
    exact_mod_cast h
  · rw [show (∑ γ ∈ s, deckCotangent (γ : SL(2,ℝ)) z
        (normalizedPlaneDerivative (planeCutoff χ) (γ • z))) =
        ∑ γ ∈ s, normalizedPlaneDerivative (T γ) z from Finset.sum_congr rfl (fun γ _ => hTransform γ),
      ← normalizedPlaneDerivative_finsetSum s T z (fun i _ => hDifferentiable i),
      normalizedPlaneDerivative_eq z hSum, normalizedPlaneDerivative_const]

end WP.V5.Spectral.OriginalWeakForm

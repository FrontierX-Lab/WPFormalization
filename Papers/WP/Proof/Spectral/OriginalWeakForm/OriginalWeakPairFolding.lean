import Papers.WP.Proof.Spectral.OriginalWeakForm.OriginalDeckCutoffFolding

/-! Fold the mixed weak/strong compact Green pairing through the literal
fundamental domain. The weak derivative only needs its a.e. deck covariance. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate BigOperators

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The localized physical derivative term, including the genuine product-rule correction. -/
def localizedWeakPair (u : ActualPDE.Surface Γ → ℂ) (W V : ℍ → GradientPair) (χ : ℂ → ℝ)
    (z : ℍ) : ℂ :=
  (χ (z : ℂ) : ℂ) * inner ℂ (W z) (V z) +
    conj (u (OrbitSurface.projection Γ z)) * inner ℂ
      (normalizedPlaneDerivative (planeCutoff χ) z) (V z)

set_option maxHeartbeats 2000000 in
/-- The fold of the local mixed pairing is the original global mixed pairing. -/
theorem localizedWeakPair_deck_sum (u : ActualPDE.Surface Γ → ℂ) (W V : ℍ → GradientPair)
    (χ : ℂ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (o z : ℍ) (R : ℝ)
    (hBound : ∀ w : ℍ, χ (w : ℂ) ≠ 0 → dist o w ≤ R + 1)
    (hOne : ∀ w : ℍ, dist (OrbitSurface.projection Γ w) (OrbitSurface.projection Γ o) ≤ R →
      orbitPeriodized Γ χ (w : ℂ) = 1)
    (hW : ∀ γ : Γ, deckCotangent (γ : SL(2,ℝ)) z (W (γ • z)) = W z)
    (hV : ∀ γ : Γ, deckCotangent (γ : SL(2,ℝ)) z (V (γ • z)) = V z)
    (hVS : dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) ≥ R → V z = 0) :
    (∑' γ : Γ, localizedWeakPair Γ u W V χ (γ • z)) = inner ℂ (W z) (V z) := by
  classical
  by_cases hz : dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) < R
  · obtain ⟨s,hOut,hScalar,hDeriv⟩ := original_cutoff_sum_derivative Γ χ hχ o z R hBound hOne hz
    have hTerm (γ : Γ) : localizedWeakPair Γ u W V χ (γ • z) =
        (χ ((γ • z : ℍ) : ℂ) : ℂ) * inner ℂ (W z) (V z) +
          conj (u (OrbitSurface.projection Γ z)) * inner ℂ
            (deckCotangent (γ : SL(2, ℝ)) z (normalizedPlaneDerivative (planeCutoff χ) (γ • z)))
            (V z) := by
      unfold localizedWeakPair
      rw [OrbitSurface.projection_smul, ← (deckCotangent (γ : SL(2, ℝ)) z).inner_map_map (W (γ • z)),
        hW γ, hV γ, ← (deckCotangent (γ : SL(2, ℝ)) z).inner_map_map
          (normalizedPlaneDerivative (planeCutoff χ) (γ • z)), hV γ]
    have hS : ∀ γ ∉ s, localizedWeakPair Γ u W V χ (γ • z) = 0 := by
      intro γ hγ
      simp [localizedWeakPair, (hOut γ hγ).1, (hOut γ hγ).2]
    rw [tsum_eq_sum hS]
    simp_rw [hTerm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hScalar, Complex.ofReal_one,
      one_mul, ← Finset.mul_sum, ← sum_inner, hDeriv, inner_zero_left, mul_zero, add_zero]
  · have h0 := hVS (le_of_not_gt hz)
    have h0' (γ : Γ) : V (γ • z) = 0 := (deckCotangent (γ : SL(2,ℝ)) z).injective (by
      rw [hV γ, h0, map_zero])
    simp [localizedWeakPair, h0, h0']

/-- The zeroth order pairing folds by the same partition and the same
compact support criterion as the differential expression. -/
theorem scalar_cutoffPair_deck_sum (F : ActualPDE.Surface Γ → ℂ) (χ : ℂ → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (o z : ℍ) (R : ℝ)
    (hBound : ∀ w : ℍ, χ (w : ℂ) ≠ 0 → dist o w ≤ R + 1)
    (hOne : ∀ w : ℍ, dist (OrbitSurface.projection Γ w) (OrbitSurface.projection Γ o) ≤ R →
      orbitPeriodized Γ χ (w : ℂ) = 1)
    (hFS : dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) ≥ R →
      F (OrbitSurface.projection Γ z) = 0) :
    (∑' γ : Γ, (χ ((γ • z : ℍ) : ℂ) : ℂ) * F (OrbitSurface.projection Γ (γ • z))) =
      F (OrbitSurface.projection Γ z) := by
  classical
  by_cases hz : dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ o) < R
  · obtain ⟨s,hOut,hScalar,_⟩ := original_cutoff_sum_derivative Γ χ hχ o z R hBound hOne hz
    simp_rw [OrbitSurface.projection_smul]
    rw [tsum_eq_sum (s := s) (fun γ hγ => by simp [(hOut γ hγ).1]), ← Finset.sum_mul,
      ← Complex.ofReal_sum, hScalar, Complex.ofReal_one, one_mul]
  · simp [hFS (le_of_not_gt hz), OrbitSurface.projection_smul]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The exact smooth physical gradient is the normalized vector of
its original two weak derivatives. -/
theorem normalizedPlaneDerivative_planeLift (v : ActualPDE.Surface Γ → ℂ)
    (hv : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet)
    (z : ℍ) : normalizedPlaneDerivative (planeLift Γ v) z = normalizedLiftGradient Γ v z := by
  obtain ⟨h₁,h₂⟩ := planeLift_fderiv_pair Γ v hv z
  simp only [normalizedPlaneDerivative, normalizedWeakGradient, h₁, h₂]
  rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem original_normalizedLiftGradient_deck (v : ActualPDE.Surface Γ → ℂ)
    (hv : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet)
    (γ : Γ) : ∀ᵐ z : ℍ ∂volume,
      deckCotangent (γ : SL(2,ℝ)) z (normalizedLiftGradient Γ v (γ • z)) =
        normalizedLiftGradient Γ v z := by
  have hU : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hD := weakGradientOn_of_C1 hU (planeLift Γ v) (contDiffOn_planeLift_one Γ v hv)
  have h := original_weak_gradient_deck Γ hD γ
  change ∀ᵐ z : ℍ ∂volume, deckCotangent (γ : SL(2,ℝ)) z
      (normalizedPlaneDerivative (planeLift Γ v) (γ • z)) = normalizedPlaneDerivative (planeLift Γ v) z at h
  simpa only [normalizedPlaneDerivative_planeLift Γ v hv] using h

end WP.V5.Spectral.OriginalWeakForm

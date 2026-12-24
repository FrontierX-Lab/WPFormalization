import Papers.WP.Proof.Spectral.CompactPositiveMinmax.FormGraph
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.CompactGreen

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

theorem compactPositiveLaplacian_memLp (φ : compactSmoothFunctions X G) :
    MemLp (positiveLaplacianValue X G φ.val) 2 X.measure :=
  (normal_positiveLaplacian_continuous X G φ.property).memLp_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

def compactPositiveLaplacianL2 (φ : compactSmoothFunctions X G) : SurfaceL2 X :=
  (compactPositiveLaplacian_memLp X G φ).toLp (positiveLaplacianValue X G φ.val)

/-- Green's identity extends by continuity from the actual smooth graph to
its completion, while retaining the literal smooth test Laplacian. -/
theorem compact_form_green (u : compactNormalFormSpace X G) (φ : compactSmoothFunctions X G) :
    ⟪compactNormalGradient X G u, compactNormalGradient X G (compactSmoothForm X G φ)⟫_ℝ =
      ⟪compactNormalMass X G u, compactPositiveLaplacianL2 X G φ⟫_ℝ := by
  let E (v : CompactFormAmbient X) : GradientL2 X := gradientLpPair X (v 1) (v 2)
  let d := compactNormalGradient X G (compactSmoothForm X G φ)
  let f := compactPositiveLaplacianL2 X G φ
  let P : Set (CompactFormAmbient X) := {v | ⟪E v, d⟫_ℝ = ⟪v 0, f⟫_ℝ}
  have hPair : Continuous (fun v : CompactFormAmbient X ↦ (v 1, v 2)) :=
    (PiLp.continuous_apply 2 _ 1).prodMk (PiLp.continuous_apply 2 _ 2)
  have hE : Continuous E := (gradientLpPair_continuous X).comp hPair
  have hP : IsClosed P := isClosed_eq (hE.inner continuous_const)
    ((PiLp.continuous_apply 2 _ 0).inner continuous_const)
  have hRange : ((compactSmoothFormEmbedding X G).range : Set (CompactFormAmbient X)) ⊆ P := by
    rintro v ⟨ψ, rfl⟩
    change ⟪compactNormalGradient X G (compactSmoothForm X G ψ), d⟫_ℝ =
      ⟪compactNormalMass X G (compactSmoothForm X G ψ), f⟫_ℝ
    rw [show d = compactNormalGradient X G (compactSmoothForm X G φ) from rfl, smooth_gradient_inner_eq]
    change (∫ p, gradientPairDensity X G ψ.val φ.val p ∂X.measure) =
      ⟪(compact_smooth_memLp X G ψ.property).toLp ψ.val,
        (compactPositiveLaplacian_memLp X G φ).toLp (positiveLaplacianValue X G φ.val)⟫_ℝ
    rw [inner_toLp_real]
    exact (compact_conformal_green_proved X G ψ.val φ.val ψ.property φ.property).2.2
  exact closure_minimal hRange hP u.property

/-- A shifted eigenpair of the completed form satisfies the original
distributional equation tested against actual smooth functions. -/
theorem compact_form_eigen_weak (u : compactNormalFormSpace X G) (a : ℝ)
    (h : ∀ v : compactNormalFormSpace X G,
      ⟪u, v⟫_ℝ = (a + 1) * ⟪compactNormalMass X G u, compactNormalMass X G v⟫_ℝ)
    (φ : compactSmoothFunctions X G) :
    ⟪compactNormalMass X G u, compactPositiveLaplacianL2 X G φ⟫_ℝ =
      a * ⟪compactNormalMass X G u, compactNormalMass X G (compactSmoothForm X G φ)⟫_ℝ := by
  have hp := h (compactSmoothForm X G φ)
  rw [compactNormalForm_inner, compact_form_green] at hp
  linarith only [hp]

end WP.V5.Spectral.NormalWeakH1

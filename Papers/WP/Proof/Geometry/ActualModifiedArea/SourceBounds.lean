import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceMean
import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.GlobalCurvature
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.Global

/-! All estimates of (N.4) on the same actual conformally regularized
WP sphere, with its original unweighted WP law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w z

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ShortCollarSelection
open WP.V5.Geometry.ConformalNormal WP.V5.AnnularMean

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

include MI Slices in
/-- Full area and bounded-geometry assertions in (N.4), for the very
same weight on the filled source in every clause. -/
theorem wp_sphere_regularized_bounds :
    ∃ K ε c C : ℝ, 0 < K ∧ 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ hs : WP.Stable 0 n,
    Integrable (fun X => (wpModifiedArea W hs X).toReal) (wpProbability G 0 n) ∧
    (∫ X, (wpModifiedArea W hs X).toReal ∂wpProbability G 0 n) ≤ C * n ∧
    ∀ X : G.Moduli 0 n (fun _ => 0),
      let M := (W.typeData 0 n hs).sourceCusps X
      letI := M.discrete
      letI := M.free
      (∀ p, |gaussianCurvature (actualWeight M) p| ≤ K) ∧
      ENNReal.ofReal ε ≤ globalInjectivityRadius (actualWeight M) ∧
      ENNReal.ofReal (c * n) ≤ wpModifiedArea W hs X ∧
      wpModifiedArea W hs X ≤ ENNReal.ofReal
        (C * n + C * actualSimpleSum (A.model 0 n X) collarDelta (fun L => L⁻¹)) := by
  obtain ⟨K,hK,hcurv⟩ := actual_filled_gaussian_curvature_uniform
  obtain ⟨ε,hε,hinj⟩ := actual_uniform_global_injectivity
  obtain ⟨D,hD,hmean⟩ := wpModifiedArea_sphere_mean_bound W T MI Slices
  let B := max D (max (2 * Real.pi) (100 * collarB ^ 2))
  have hDB : D ≤ B := le_max_left _ _
  refine ⟨K,ε,capLowerMass,B,hK,hε,capLowerMass_positive,hD.trans_le hDB,?_⟩
  intro n hn hs
  have hmean' := hmean n hn hs
  refine ⟨hmean'.1,hmean'.2.trans (mul_le_mul_of_nonneg_right hDB (by positivity)),?_⟩
  intro X
  dsimp only
  let M := (W.typeData 0 n hs).sourceCusps X
  let := M.discrete
  let := M.free
  refine ⟨hcurv _ _ M,(hinj _ _ M).le,wp_modified_area_lower W hs X,?_⟩
  have h := wp_modified_area_upper W hs X
  simp only [Nat.cast_zero,mul_zero,zero_sub] at h
  let Z := actualSimpleSum (A.model 0 n X) collarDelta (fun L => L⁻¹)
  have hZ : 0 ≤ Z := by
    apply Finset.sum_nonneg
    intro γ _
    exact inv_nonneg.mpr ((A.model 0 n X).curves.representative γ).period_pos.le
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 0 ≤ 2 * Real.pi * (-2 + (n:ℝ)) := mul_nonneg (by positivity) (by linarith)
  have hB₁ : 2 * Real.pi ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂ : 100 * collarB ^ 2 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  apply h.trans
  rw [←ENNReal.ofReal_add hbase (mul_nonneg (by positivity) hZ)]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    ((mul_le_mul_of_nonneg_left (show -2 + (n:ℝ) ≤ n by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hB₁ (by positivity)))
    (mul_le_mul_of_nonneg_right hB₂ hZ))

end WP.V5.Spectral.ModifiedArea

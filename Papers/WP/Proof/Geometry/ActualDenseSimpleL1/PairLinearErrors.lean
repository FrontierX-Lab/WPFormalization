import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Intersections
import Papers.WP.Proof.Geometry.SimplePairMoments.DiagonalLimit

/-! The actual simple intersecting and coincident ordered-pair errors
are linear in the number of cusps in Appendix U's diverging-genus regime. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u v w z
open scoped Topology

namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.IntersectingPairs WP.V5.Stage1.SimplePairs
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

/-- On the original WP surfaces, simple intersecting and coincident pairs
have absolute expected contributions of order `n`, with one constant before
all bounded tests on a fixed length box. -/
theorem actual_simple_dense_pair_errors_linear
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (B : SourceBundle A AC.complete_domain)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      ∀ (f₁ f₂ : ℝ → ℝ), Measurable f₁ → Measurable f₂ →
        ∀ (C₁ C₂ : ℝ), (∀ t ∈ Icc (0 : ℝ) L, |f₁ t| ≤ C₁) →
          (∀ t ∈ Icc (0 : ℝ) L, |f₂ t| ≤ C₂) →
          let I (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :=
            weightedSum H T X L (fun x => f₁ (x 0) * f₂ (x 1))
          let D (X : G.Moduli (gs i) (ns i) (fun _ => 0)) := diagonalWeightSum H X L f₁ f₂
          let μ := wpProbability G (gs i) (ns i)
          Integrable I μ ∧ Integrable D μ ∧
            (∫ X, |I X| ∂μ) ≤ C * (C₁ * C₂) * (ns i : ℝ) ∧
            (∫ X, |D X| ∂μ) ≤ C * (C₁ * C₂) * (ns i : ℝ) := by
  classical
  obtain ⟨K,G₀,hCross⟩ := weighted_mean_bound H T A AC B MI L hL
  obtain ⟨G₁,hSingle⟩ := simpleSum_integrable_and_mean H T MI
  let K₀ := max 1 (K : ℝ)
  let center := ∫ t in Icc (0 : ℝ) L, t * criticalPlanarDensity P G t
  let M := |center| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hCenter : center < M := (le_abs_self center).trans_lt (lt_add_one _)
  have hK : 0 < K₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hRate := (actual_simple_count_mean_dense H T MI gs ns hg hd L hL).eventually
    (eventually_lt_nhds hCenter)
  refine ⟨K₀ * M,mul_pos hK hM,?_⟩
  filter_upwards [hg.eventually_ge_atTop G₀, hg.eventually_ge_atTop G₁,
    (cusps_tendsto gs ns hg hd).eventually_ge_atTop 1, hRate] with i hi₀ hi₁ hn hr
  intro f₁ f₂ hf₁ hf₂ C₁ C₂ h₁ h₂
  dsimp only
  let count (X : G.Moduli (gs i) (ns i) (fun _ => 0)) := simpleSum H X L (fun _ => (1 : ℝ))
  let μ := wpProbability G (gs i) (ns i)
  have hCount : Integrable count μ :=
    (hSingle (gs i) hi₁ (ns i) L hL _ measurable_const 1 (by simp)).1
  have hCountNonneg : 0 ≤ ∫ X, count X ∂μ :=
    integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => zero_le_one))
  have hnR : 0 < (ns i : ℝ) := by exact_mod_cast (show 0 < ns i by omega)
  have hBound : (∫ X, count X ∂μ) ≤ M * (ns i : ℝ) := (div_le_iff₀ hnR).mp hr.le
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0 ⟨le_rfl,hL⟩)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0 ⟨le_rfl,hL⟩)
  have hProd : 0 ≤ C₁ * C₂ := mul_nonneg hC₁ hC₂
  have hWeight := product_test_bound L hL f₁ f₂ C₁ C₂ h₁ h₂
  have hDiagonal : Integrable (fun X => diagonalWeightSum H X L f₁ f₂) μ := by
    simpa only [diagonalWeightSum_eq_single] using
      (hSingle (gs i) hi₁ (ns i) L hL (fun s => f₁ s * f₂ s) (hf₁.mul hf₂) (C₁ * C₂) hWeight).1
  have hPoint (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :
      |diagonalWeightSum H X L f₁ f₂| ≤ (C₁ * C₂) * count X := by
    rw [diagonalWeightSum_eq_single]
    unfold count simpleSum
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum (fun γ hγ => ?_)
    have hShort := (Finset.mem_filter.mp hγ).1
    rw [mul_one]
    exact hWeight (H.length γ) ⟨(H.length_pos γ).le, (H.mem_shortPrimitive X L γ).mp hShort⟩
  have hIntersect := hCross (gs i) hi₀ (ns i) f₁ f₂ hf₁ hf₂ C₁ C₂ h₁ h₂
  refine ⟨hIntersect.1,hDiagonal,?_,?_⟩
  · calc
      _ ≤ ((K : ℝ) * (C₁ * C₂)) * (∫ X, count X ∂μ) := hIntersect.2
      _ ≤ (K₀ * (C₁ * C₂)) * (M * (ns i : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hProd)
          hBound hCountNonneg (mul_nonneg hK.le hProd)
      _ = _ := by ring
  · calc
      _ ≤ ∫ X, (C₁ * C₂) * count X ∂μ :=
        integral_mono hDiagonal.abs (hCount.const_mul _) hPoint
      _ = (C₁ * C₂) * (∫ X, count X ∂μ) := integral_const_mul _ _
      _ ≤ (K₀ * (C₁ * C₂)) * (M * (ns i : ℝ)) := by
        apply mul_le_mul _ hBound hCountNonneg (mul_nonneg hK.le hProd)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (K : ℝ)) hProd
      _ = _ := by ring

end WP.V5.DenseSimple

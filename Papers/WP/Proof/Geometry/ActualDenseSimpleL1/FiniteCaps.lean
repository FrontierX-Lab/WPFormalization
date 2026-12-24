import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.RealCatalog
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Partition

/-! Finite cusp-type truncations on the original primitive catalogue.
The statistic is identified with the literal filtered original curve sum. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators
universe u v w z
namespace WP.V5.DenseSimple
open Set MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) {g n : ℕ}

def finiteCapStatistic (K : ℕ) (L : ℝ) (f : ℝ → ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  ∑ k ∈ Finset.range K, typeSum H X k L f

theorem finiteCapStatistic_eq_original_filter (K : ℕ) (L : ℝ) (f : ℝ → ℝ)
    (X : G.Moduli g n (fun _ => 0)) :
    finiteCapStatistic H K L f X =
      ∑ γ ∈ (shortPlanarFamily H X L).filter
        (fun γ => planarPrimitiveCuspType H γ < K), f (H.length γ) := by
  classical
  unfold finiteCapStatistic typeSum
  simp_rw [←shortPlanarFamily_fiber H X L,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  simp only [Finset.sum_ite_eq,Finset.mem_range]

theorem finiteCapStatistic_nonnegative (K : ℕ) (L : ℝ) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (X : G.Moduli g n (fun _ => 0)) :
    0 ≤ finiteCapStatistic H K L f X := by
  classical
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf _))

theorem finiteCapStatistic_le_original_simple (K : ℕ) (L : ℝ) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (X : G.Moduli g n (fun _ => 0)) :
    finiteCapStatistic H K L f X ≤ simpleSum H X L f := by
  classical
  rw [finiteCapStatistic_eq_original_filter]
  unfold simpleSum
  apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hf _)
  intro γ hγ
  have hs := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
  obtain ⟨S,hS⟩ := hs.2
  exact Finset.mem_filter.mpr ⟨hs.1,H.planar_simple γ S hS⟩

variable (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
theorem finiteCapStatistic_measurable (hg : 1 ≤ g) (K : ℕ) (L : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (finiteCapStatistic H (g:=g) (n:=n) K L f) := by
  classical
  unfold finiteCapStatistic
  exact Finset.measurable_sum _ (fun k _ => typeSum_real_measurable H T MI hg k L f hf)

end WP.V5.DenseSimple

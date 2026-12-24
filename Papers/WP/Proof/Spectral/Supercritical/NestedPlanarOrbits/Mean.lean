import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Integral
import Papers.WP.Proof.Combinatorics.RootedNonleading.Subset

/-! Genuine SAME-G scalar MI for the complete original nested path classes.
The existing finite-subset statistic supplies the actual orbit sum; no count,
expectation or class-integration formula is added as a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.NestedPlanarOrbits
open WP.External WP.RandomGeometry WP.V5.Stage1.NestedPlanar
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading MeasureTheory Set
open scoped Classical ENNReal
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    {g n:ℕ}

lemma actual_nested_class_volume_ratio_upper (hg:2≤g)(hn:1≤n)
    (a b:ℕ)(hab:a+b≤n)(delta:ℝ)(x:Fin 2→ℝ)(hx:∀i,x i∈Icc (0:ℝ) delta):
    (∑o∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n),
      (T.cut o.val).volumeProduct G x)/cuspVolume G g n≤
      Real.exp (2*delta)*nestedPlanarPrefactor P g n a b:=by
  have hV:0≤cuspVolume G g n:=ENNReal.toReal_nonneg
  calc
    _≤(Real.exp (2*delta)*(∑o∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n),
        (T.cut o.val).volumeProduct G (fun _=>0)))/cuspVolume G g n:=by
      apply div_le_div_of_nonneg_right _ hV
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun o _=>actual_two_edge_boundary_error T o.val delta x hx)
    _=Real.exp (2*delta)*((∑o∈rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b) (g:=g) (n:=n),
        (T.cut o.val).volumeProduct G (fun _=>0))/cuspVolume G g n):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (actual_nested_class_zero_prefactor_upper T hg hn a b hab) (Real.exp_pos _).le

/-- Actual normalized WP expectation on EVERY bounded Borel rectangle is
bounded by the original labelled prefactor and the exact physical Jacobian.
The old orientation-only coefficient is genuinely bounded by one in the
reused scalar MI theorem; no 1/r! or equality-to-one is silently asserted. -/
theorem actual_nested_path_window_mean_upper (MI:MirzakhaniIntegration G H T)
    (hg:3≤g)(hn:1≤n)(a b:ℕ)(hab:a+b≤n)
    (I:Fin 2→Set ℝ)(hI:∀i,MeasurableSet (I i))(delta:ℝ)
    (hsub:∀i,I i⊆Icc (0:ℝ) delta):
    (∫⁻X:G.Moduli g n (fun _=>0),
      subsetStatistic T pathSkeleton planarVertices (fun _=>0)
        (rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b))
        (pantsWindowTest I) X ∂wpProbability G g n)≤
      ENNReal.ofReal (Real.exp (2*delta)*nestedPlanarPrefactor P g n a b*pantsWindowWeight 2 I):=by
  apply (actual_subset_probability_integral_le T pathSkeleton planarVertices (fun _=>0)
    (rootedClassSet T pathSkeleton planarVertices (fun _=>0) (cuspNumbers n a b)) MI hg hn
    _ (pantsWindowTest_measurable I hI)).trans
  apply physical_window_integral_upper _ I hI delta
    (Real.exp (2*delta)*nestedPlanarPrefactor P g n a b)
    (mul_nonneg (Real.exp_pos _).le (nested_prefactor_nonneg P g n a b hn)) hsub
  intro x hx
  exact actual_nested_class_volume_ratio_upper T (by omega) hn a b hab delta x (fun i=>hsub i (hx i))

end WP.V5.Stage1.NestedPlanarOrbits

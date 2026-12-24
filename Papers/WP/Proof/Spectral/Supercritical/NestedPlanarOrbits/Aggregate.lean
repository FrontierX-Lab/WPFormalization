import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarOrbits.Windows

/-! Complete actual nested-path statistic across every allowed cusp type.
The finite class sums and their WP means are genuine internal constructions. -/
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

def allNestedPathStatistic (R delta:ℝ)(X:G.Moduli g n (fun _=>0)):ℝ≥0∞:=
  ∑j:Fin n,∑k:Fin n,
    if j.val+1+(k.val+2)≤n then nestedPathRectangleStatistic T (j.val+1) (k.val+2) R delta X else 0

lemma all_nested_path_statistic_measurable (MI:MirzakhaniIntegration G H T)(R delta:ℝ):
    Measurable (allNestedPathStatistic T (g:=g) (n:=n) R delta):=by
  unfold allNestedPathStatistic
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact nested_path_rectangle_measurable T MI _ _ R delta
  · exact measurable_const

/-- Actual SAME WP expectation of all nested path classes is bounded by the
complete original numerical two-rectangle sum. No fixed cusp cap is used. -/
theorem actual_all_nested_path_mean_upper (MI:MirzakhaniIntegration G H T)
    (hg:3≤g)(hn:1≤n)(R delta:ℝ)(hR:0≤R)(hd:0≤delta):
    (∫⁻X,allNestedPathStatistic T (g:=g) (n:=n) R delta X ∂wpProbability G g n)≤
      ENNReal.ofReal (Real.exp (2*delta)*nestedZeroBoundaryRectangleSum P g n R delta):=by
  let f:Fin n→Fin n→G.Moduli g n (fun _=>0)→ℝ≥0∞:=fun j k X=>
    if j.val+1+(k.val+2)≤n then nestedPathRectangleStatistic T (j.val+1) (k.val+2) R delta X else 0
  let v:Fin n→Fin n→ℝ:=fun j k=>
    if j.val+1+(k.val+2)≤n then nestedPlanarPrefactor P g n (j.val+1) (k.val+2)*
      nestedRectangleMoment (primitivePlanarEffectiveScale g n) R delta (j.val+1) (k.val+2) else 0
  have hv (j k:Fin n):0≤v j k:=by
    dsimp only [v]
    split_ifs
    · exact mul_nonneg (nested_prefactor_nonneg P g n _ _ hn)
        (nested_rectangle_moment_nonneg _ R delta _ _ hR hd (by omega) (by omega))
    · exact le_rfl
  have hm (j k:Fin n):Measurable (f j k):=by
    dsimp only [f]
    split_ifs
    · exact nested_path_rectangle_measurable T MI _ _ R delta
    · exact measurable_const
  have hi (j k:Fin n):
      (∫⁻X,f j k X ∂wpProbability G g n)≤ENNReal.ofReal (Real.exp (2*delta)*v j k):=by
    dsimp only [f,v]
    split_ifs with hab
    · have hh:=actual_nested_path_rectangle_mean_upper T MI hg hn _ _ hab R delta
      simpa only [mul_assoc] using hh
    · simp
  change (∫⁻X,(∑j:Fin n,∑k:Fin n,f j k X) ∂wpProbability G g n)≤_
  rw [lintegral_finsetSum _ (fun j _=>Finset.measurable_sum _ (fun k _=>hm j k))]
  simp_rw [lintegral_finsetSum _ (fun k _=>hm _ k)]
  calc
    _≤∑j:Fin n,∑k:Fin n,ENNReal.ofReal (Real.exp (2*delta)*v j k):=
      Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun k _=>hi j k))
    _=ENNReal.ofReal (∑j:Fin n,∑k:Fin n,Real.exp (2*delta)*v j k):=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>Finset.sum_nonneg (fun k _=>mul_nonneg (Real.exp_pos _).le (hv j k)))]
      apply Finset.sum_congr rfl
      intro j _
      exact (ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg (Real.exp_pos _).le (hv j k))).symm
    _=_:=by
      congr 1
      simp_rw [←Finset.mul_sum]
      rfl


end WP.V5.Stage1.NestedPlanarOrbits

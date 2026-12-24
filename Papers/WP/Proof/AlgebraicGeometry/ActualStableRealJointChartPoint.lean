import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothRepresentatives

/-! Physical disintegration into constant chart germs on a one-point measurable space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)


theorem chart_of_point {X : Type} [MeasurableSpace X] [Subsingleton X] (x : X)
    (ν : Measure X) (L : Fin n → ℝ) {N : ℕ} (U : (domains hr).FiniteCover N)
    (h : ∀ j z, 0 ≤ weightedDensity hr U (smoothSlice hr L) j z)
    (ht : ν univ = ENNReal.ofReal (∑ j, ∫ z, weightedDensity hr U (smoothSlice hr L) j z)) :
    ChartApproximation hr ν L := by
  let v := weightedDensity hr U (smoothSlice hr L)
  refine ⟨N,U,smoothCusp hr,smoothCuspLaw hr,fun _ => smoothSlice hr L,
    fun _ => smoothSliceLaw hr L,fun _ _ => x,v,fun _ => measurable_const,
    weightedDensity_integrable hr U _,fun j => Eventually.of_forall (h j),?_,?_⟩
  · ext A hA
    rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp only [measure_empty]
    have hAU : A = univ := Set.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha
    have hp (j : Fin N) : 0 ≤ ∫ z, v j z := integral_nonneg (h j)
    rw [hAU,ht,Measure.finsetSum_apply,ENNReal.ofReal_sum_of_nonneg (fun j _ => hp j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply measurable_const MeasurableSet.univ,preimage_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal (weightedDensity_integrable hr U _ j)
        (Eventually.of_forall (h j))]
  intro j
  simpa only [v,sub_self,norm_zero,integral_zero] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

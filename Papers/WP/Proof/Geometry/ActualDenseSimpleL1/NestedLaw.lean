import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.NestedNumerics
import Papers.WP.Proof.RandomGeometry.GeneralPlanarRemainderFiberSums

/-! Actual nested planar-orbit means on arbitrary fixed length boxes.
The exact original integration law supplies finiteness, without a small
collar-window assumption or an additional moment premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
  {g n r : ℕ} {k : Fin r → ℕ}

include MI in
theorem nested_all_lengths_mean (hg : 2 ≤ g) (hn : (∑ i, k i) < n)
    (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i)) (L : ℝ)
    (hL : 0 ≤ L) (hsub : ∀ i, I i ⊆ Icc 0 L) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal)
        (wpProbability G g n) ∧
    (∫X : G.Moduli g n (fun _ => 0),
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal
        ∂wpProbability G g n) ≤ generalPlanarRemainderNumericalBound P g n r (∑ i, k i) L := by
  have hs : WP.Stable g n := by unfold WP.Stable;omega
  have hV : 0 < volumeModel P g n := diagonal_volume_pos_nonempty P g n (by omega) hs
  have hmass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  have hterms : ∀o : GeneralPlanarRemainderOrbit T g n r k,
      T.coefficient o.val.val * generalPlanarCutWindowIntegral (G:=G) (T.cut o.val.val) I ≠ ⊤ := by
    intro o
    exact ENNReal.mul_ne_top
      (ne_top_of_le_ne_top (by simp) (multicurve_coefficient_le_one T o.val.val))
      (generalPlanarRemainder_cut_integral_ne_top T (by omega) hn o I L hL hsub)
  have hEq := generalPlanarRemainder_probability_lintegral T MI hg
    (by intro he;have hh : n = 0 := (Prod.mk.inj he).2;omega)
    k (pantsWindowTest I) (pantsWindowTest_measurable I hI)
  have hNN : (∫⁻X : G.Moduli g n (fun _ => 0),
      generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X
        ∂wpProbability G g n) ≠ ⊤ := by
    rw [hEq,tsum_fintype]
    apply ENNReal.mul_ne_top
    · rw [hmass]
      exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hV).ne'
    · exact ENNReal.sum_ne_top.mpr (fun o _ => hterms o)
  have hm := generalPlanarRemainderWindowSum_measurable H T MI (g:=g) (n:=n) k I hI
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hNN,?_⟩
  have hreal : (∫X : G.Moduli g n (fun _ => 0),
      (generalPlanarRemainderWindowSum T g n r k (pantsWindowTest I) X).toReal
        ∂wpProbability G g n) =
      ∑o : GeneralPlanarRemainderOrbit T g n r k,generalPlanarRemainderMomentTerm T o I := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hNN),hEq,hmass,
      ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hV.le,tsum_fintype]
    change (volumeModel P g n)⁻¹ *
      (∑ o : GeneralPlanarRemainderOrbit T g n r k,
        T.coefficient o.val.val *
          generalPlanarCutWindowIntegral (G:=G) (T.cut o.val.val) I).toReal = _
    rw [ENNReal.toReal_sum (fun o _ => hterms o),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [ENNReal.toReal_mul,generalPlanarRemainderMomentTerm]
    ring
  rw [hreal,generalPlanarRemainder_sum_by_budget T (by omega)]
  unfold generalPlanarRemainderNumericalBound
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  exact generalPlanarRemainder_fiber_term_upper T hg hn a d
    (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) I L hL hsub

include MI in
/-- Genuine actual nested configurations, including every fixed original
cusp type, are negligible at n^r scale on a fixed physical length box. -/
theorem actual_nested_dense_mean_zero (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hDense : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (k : Fin r → ℕ) (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (L : ℝ) (hL : 0 ≤ L) (hsub : ∀ i, I i ⊆ Icc 0 L) :
    (∀ᶠ j in atTop,Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      (generalPlanarRemainderWindowSum T (gs j) (ns j) r k (pantsWindowTest I) X).toReal)
        (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      (generalPlanarRemainderWindowSum T (gs j) (ns j) r k (pantsWindowTest I) X).toReal
        ∂wpProbability G (gs j) (ns j)) / (ns j : ℝ)^r) atTop (𝓝 0) := by
  have hn := cusps_tendsto gs ns hg hDense
  have hgood : ∀ᶠ j in atTop,2 ≤ gs j ∧ (∑ i, k i) < ns j :=
    (hg.eventually_ge_atTop 2).and (hn.eventually_gt_atTop _)
  refine ⟨?_,?_⟩
  · filter_upwards [hgood] with j hj
    exact (nested_all_lengths_mean T MI hj.1 hj.2 I hI L hL hsub).1
  · apply squeeze_zero' (Eventually.of_forall (fun j =>
      div_nonneg (integral_nonneg (fun _ => ENNReal.toReal_nonneg)) (by positivity))) ?_
      (nested_numerical_cusp_scale_zero P r (∑ i, k i) L gs ns hg hDense)
    filter_upwards [hgood] with j hj
    exact div_le_div_of_nonneg_right
      (nested_all_lengths_mean T MI hj.1 hj.2 I hI L hL hsub).2 (by positivity)

end WP.V5.DenseSimple

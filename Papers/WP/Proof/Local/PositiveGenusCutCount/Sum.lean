import Papers.WP.Proof.Local.PositiveGenusCutCount.Patterns

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCutCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.PositiveGenusWindow WP.V5.Local.ParabolicMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- Only the original actual genus/stability predicates are used. -/
def actualPositivePatternTerm {g n : ℕ} (hs : WP.Stable g n) (M : ℕ) (W : ℝ)
    (i : BoundedPatternIndex M) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  if 0 < i.2.1.val then
    if WP.Stable i.2.1.val (i.2.2.1.val+i.1.val) then
      actualPatternBoxCount W0 T hs i.2.2.2 i.2.1.val i.2.2.1.val W X
    else 0
  else 0

/-- Complete finite bounded numerical filter on ACTUAL geometric Windows.
No old tuple orbit-tag predicate occurs in this statistic. -/
def actualAllPositiveBoxCount {g n : ℕ} (hs : WP.Stable g n) (M : ℕ) (W : ℝ)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑i : BoundedPatternIndex M,actualPositivePatternTerm W0 T hs M W i X

include Slices in
theorem measurable_actualPositivePatternTerm {g n : ℕ} (hs : WP.Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (M : ℕ) (W : ℝ) (i : BoundedPatternIndex M) :
    Measurable (actualPositivePatternTerm W0 T hs M W i) := by
  unfold actualPositivePatternTerm
  split_ifs
  · exact measurable_actualPatternBoxCount W0 Slices T hs h11 h20 _ _ _ W
  · exact measurable_const
  · exact measurable_const

include Slices in
theorem actualPositivePatternTerm_expectation_eq_old
    (MI : MirzakhaniIntegration G H T) {g n : ℕ} (hs : WP.Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (M : ℕ) (W : ℝ) (i : BoundedPatternIndex M) :
    (∫⁻X,actualPositivePatternTerm W0 T hs M W i X ∂wpProbability G g n)=
      ∫⁻X,positivePatternTerm T M W i X ∂wpProbability G g n := by
  unfold actualPositivePatternTerm positivePatternTerm
  split_ifs
  · exact actualPatternBoxCount_expectation_eq_old W0 Slices T MI hs h11 h20 _ _ _ W
  · rfl
  · rfl

include Slices in
theorem actualAllPositiveBoxCount_expectation_eq_old
    (MI : MirzakhaniIntegration G H T) {g n : ℕ} (hs : WP.Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) (M : ℕ) (W : ℝ) :
    (∫⁻X,actualAllPositiveBoxCount W0 T hs M W X ∂wpProbability G g n)=
      ∫⁻X,allPositiveGenusBoxCount T M W X ∂wpProbability G g n := by
  unfold actualAllPositiveBoxCount allPositiveGenusBoxCount
  rw [lintegral_finsetSum _ (fun i _=>measurable_actualPositivePatternTerm W0 Slices T hs h11 h20 M W i),
    lintegral_finsetSum _ (fun i _=>measurable_positivePatternTerm T MI M W i g n)]
  exact Finset.sum_congr rfl (fun i _=>
    actualPositivePatternTerm_expectation_eq_old W0 Slices T MI hs h11 h20 M W i)

include Slices in
/-- Genuine ACTUAL geometric Window count, normalized by the SAME physical
area, has vanishing expectation. This closes the scalar source identification
without an old orbitMem or a pointwise tuple-label equality assumption. -/
theorem actual_complete_positive_box_mean_zero
    (MI : MirzakhaniIntegration G H T) (M : ℕ) (W : ℝ) (hW : 0≤W)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,actualAllPositiveBoxCount W0 T (hs m) M W X ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
  apply (actual_all_positive_genus_box_count_mean_zero T MI M W hW gs ns hs hg lam hlam hd).congr'
  filter_upwards [hg.eventually_ge_atTop 3] with m hm
  have h11 : (gs m,ns m)≠(1,1):=by intro he;have hh:=congrArg Prod.fst he;omega
  have h20 : (gs m,ns m)≠(2,0):=by intro he;have hh:=congrArg Prod.fst he;omega
  rw [actualAllPositiveBoxCount_expectation_eq_old W0 Slices T MI (hs m) h11 h20 M W]

end WP.V5.Local.PositiveCutCount

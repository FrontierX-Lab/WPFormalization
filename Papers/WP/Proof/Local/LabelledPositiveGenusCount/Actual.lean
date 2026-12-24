import Papers.WP.Proof.Local.LabelledPositiveGenusCount.Mean

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace WP.V5.Local.LabelledPositiveCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.PositiveCutCount WP.V5.Local.ParabolicMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H)

def actualGraphBoxCount {g n K M : ℕ} (hs : Stable g n)
    (i : GraphIndex K M) (W : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  actualClassSubsetCount W0 T hs (graphSkeleton i) {graphRoot i} (fun _=>graphGenus i)
    (rootedClassSet T (graphSkeleton i) {graphRoot i} (fun _=>graphGenus i) (fun _=>graphCusps i)) W X

def actualPositiveGraphTerm {g n K M : ℕ} (hs : Stable g n)
    (i : GraphIndex K M) (W : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  if Valid i then actualGraphBoxCount W0 T hs i W X else 0

/-- Literal finite sum of actual geometric Window counts; each summand
uses its own full descriptor and every original boundary/cusp label. -/
def actualAllPositiveGraphCount {g n : ℕ} (hs : Stable g n) (K M : ℕ)
    (W : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑i : GraphIndex K M,actualPositiveGraphTerm W0 T hs i W X

include Slices in
theorem measurable_actualPositiveGraphTerm {g n K M : ℕ} (hs : Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) (i : GraphIndex K M) (W : ℝ) :
    Measurable (actualPositiveGraphTerm W0 T hs i W) := by
  unfold actualPositiveGraphTerm
  split_ifs
  · exact measurable_actualClassSubsetCount W0 Slices T hs h11 h20 _ _ _ _ W
  · exact measurable_const

include Slices in
theorem actualAllPositiveGraphCount_expectation_eq_old
    (MI : MirzakhaniIntegration G H T) {g n : ℕ} (hs : Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) (K M : ℕ) (W : ℝ) :
    (∫⁻X,actualAllPositiveGraphCount W0 T hs K M W X ∂wpProbability G g n)=
      ∫⁻X,allPositiveGraphCount T K M W X ∂wpProbability G g n := by
  unfold actualAllPositiveGraphCount allPositiveGraphCount
  rw [lintegral_finsetSum _ (fun i _=>measurable_actualPositiveGraphTerm W0 Slices T hs h11 h20 i W),
    lintegral_finsetSum _ (fun i _=>measurable_positiveGraphTerm T MI i W g n)]
  apply Finset.sum_congr rfl
  intro i _
  unfold actualPositiveGraphTerm positiveGraphTerm
  split_ifs
  · exact actualClassSubsetCount_expectation_eq_old W0 Slices T MI hs h11 h20 _ _ _ _ W
  · rfl

include Slices in
/-- Vanishing mean of the actual full bounded labelled-graph count. No
edge permutation of the original physical Window or old orbitMem is used. -/
theorem actual_all_labelled_positive_count_mean_zero
    (MI : MirzakhaniIntegration G H T) (K M : ℕ) (W : ℝ) (hW : 0≤W)
    (gs ns : ℕ→ℕ) (hs : ∀m,Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,actualAllPositiveGraphCount W0 T (hs m) K M W X ∂wpProbability G (gs m) (ns m))
      atTop (𝓝 0) := by
  apply (allPositiveGraphCount_normalized_mean_zero T MI K M W hW gs ns hs hg lam hlam hd).congr'
  filter_upwards [hg.eventually_ge_atTop 3] with m hm
  have h11 : (gs m,ns m)≠(1,1):=by intro he;have hh:=congrArg Prod.fst he;omega
  have h20 : (gs m,ns m)≠(2,0):=by intro he;have hh:=congrArg Prod.fst he;omega
  rw [actualAllPositiveGraphCount_expectation_eq_old W0 Slices T MI (hs m) h11 h20 K M W]

end WP.V5.Local.LabelledPositiveCount

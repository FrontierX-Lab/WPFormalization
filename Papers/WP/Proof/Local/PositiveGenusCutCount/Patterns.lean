import Papers.WP.Proof.Local.PositiveGenusCutCount.Subset

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCutCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.PositiveGenusWindow WP.V5.SourceSlotRealization
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H)

def actualPatternBoxCount {g n k : ℕ} (hs : WP.Stable g n)
    (p : SlotPattern k) (h a : ℕ) (W : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  actualClassSubsetCount W0 T hs (skeleton p) {root p} (fun _=>h)
    (rootedClassSet T (skeleton p) {root p} (fun _=>h) (fun _=>a)) W X

include Slices in
theorem measurable_actualPatternBoxCount {g n k : ℕ} (hs : WP.Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) (p : SlotPattern k) (h a : ℕ) (W : ℝ) :
    Measurable (actualPatternBoxCount W0 T hs p h a W) :=
  measurable_actualClassSubsetCount W0 Slices T hs h11 h20 _ _ _ _ _

include Slices in
theorem actualPatternBoxCount_expectation_eq_old
    (MI : MirzakhaniIntegration G H T) {g n k : ℕ} (hs : WP.Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) (p : SlotPattern k) (h a : ℕ) (W : ℝ) :
    (∫⁻X,actualPatternBoxCount W0 T hs p h a W X ∂wpProbability G g n)=
      ∫⁻X,patternBoxCount T p h a W X ∂wpProbability G g n :=
  actualClassSubsetCount_expectation_eq_old W0 Slices T MI hs h11 h20 _ _ _ _ W

end WP.V5.Local.PositiveCutCount

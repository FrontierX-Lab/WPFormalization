import Papers.WP.Proof.Local.PositiveGenusWindow.FiniteSum
import Papers.WP.Proof.Critical.TrueCutExpectation.Expectation
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.LengthKernel
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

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
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.RawFibre

/-- The literal two original physical box indicators agree, including r=0
and arbitrary W. This is a pointwise function identity, not a measure-a.e.
change of length domain. -/
theorem cutLengthTest_eq_pantsWindowTest (r : ℕ) (W : ℝ) :
    cutLengthTest r W=pantsWindowTest (fun _=>Icc (0:ℝ) W) := by
  funext x
  have he : x∈cutLengthBox r W ↔ ∀i,x i∈Icc (0:ℝ) W:=by
    change ((∀i,0≤x i) ∧ (∀i,x i≤W))↔∀i,0≤x i ∧ x i≤W
    exact forall_and.symm
  simp only [cutLengthTest,Set.indicator,pantsWindowTest,he]
  split_ifs <;> rfl

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- Actual ordered geometric Window tuples filtered by THEIR constructed
cut descriptor's numerical class in J. This does not assert old orbitMem. -/
def actualClassSubsetCount {g n r q : ℕ} (hs : WP.Stable g n)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q→ℕ)
    (J : Finset (RootedOrbits T S U h (g:=g) (n:=n))) (W : ℝ)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑o∈J,trueShapeLengthSum A hc (sourceCuspEquiv W0 g n hs) (T.cut o.val) W (fun _=>1) X

include Slices in
theorem measurable_actualClassSubsetCount {g n r q : ℕ} (hs : WP.Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q→ℕ)
    (J : Finset (RootedOrbits T S U h (g:=g) (n:=n))) (W : ℝ) :
    Measurable (actualClassSubsetCount W0 T hs S U h J W) := by
  apply Finset.measurable_sum
  intro o _
  have Law:=WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W0 Slices
    (sourceCuspEquiv W0 g n hs) hs
  exact (Law (sourceCuspEquiv_labels W0 g n hs) h11 h20 r (T.cut o.val)
    (T.cut_stable o.val) (T.cut_connected o.val) (T.cut_euler o.val) W (fun _=>1) measurable_const).1

include Slices in
/-- Exact SAME-WP probability integral equality. The genuine scalar length
law is supplied internally; source cusp labels and every complete allocation
are retained. No pointwise old-tag identification is used or assumed. -/
theorem actualClassSubsetCount_expectation_eq_old
    (MI : MirzakhaniIntegration G H T) {g n r q : ℕ} (hs : WP.Stable g n)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q→ℕ)
    (J : Finset (RootedOrbits T S U h (g:=g) (n:=n))) (W : ℝ) :
    (∫⁻X,actualClassSubsetCount W0 T hs S U h J W X ∂wpProbability G g n)=
      ∫⁻X,subsetStatistic T S U h J (pantsWindowTest (fun _=>Icc (0:ℝ) W)) X ∂wpProbability G g n := by
  have Law:=WP.V5.Stage1.TrueCutClassical.genuine_marked_length_cut A hc W0 Slices
    (sourceCuspEquiv W0 g n hs) hs
  have he(o : RootedOrbits T S U h (g:=g) (n:=n)):=
    true_shape_integral_eq_old A T hc (sourceCuspEquiv W0 g n hs) W0 Slices hs Law
      (sourceCuspEquiv_labels W0 g n hs) h11 h20 MI o.val W
  unfold actualClassSubsetCount subsetStatistic
  rw [lintegral_finsetSum _ (fun o _=>(he o).1),
    lintegral_finsetSum _ (fun o _=>MI.orbitSum_measurable o.val _
      (pantsWindowTest_measurable _ (fun _=>measurableSet_Icc)))]
  apply Finset.sum_congr rfl
  intro o _
  simp only [wpProbability,lintegral_smul_measure,smul_eq_mul,
    (he o).2,cutLengthTest_eq_pantsWindowTest]

end WP.V5.Local.PositiveCutCount

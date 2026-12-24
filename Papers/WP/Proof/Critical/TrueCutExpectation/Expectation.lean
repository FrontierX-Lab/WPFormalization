import Papers.WP.Proof.Critical.TrueCutExpectation.KernelComparison
import Papers.WP.Proof.Critical.TrueCutExpectation.CatalogueMajorant

/-! OWN finite expectation consumer of the generic classical length law.
No pointwise equality between true and old tuple tags is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal Topology
namespace WP.V5.Stage1.TrueCutExpectation
open Set MeasureTheory Filter WP.External WP.External.HyperbolicPacking
open WP.Critical WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource TrueCutRecording
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A) {g n : ℕ}
local notation "B" X:max => A.model g n X
local notation "l" X:max => CoherentLift.chosenSourceLift (BorderedGeometry.surface (B X))

variable (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (CoherentLift.chosenSourceLift (A.model g n X).surface).group)
  {S : SourceBundle A hcA} (W0 : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W0)
  (hg : WP.Stable g n) (Law : GenuineLengthCutIntegrationTarget A hcA β W0 Slices hg)
  (hlabels : SourceLabelsAgree A hcA β W0 hg) (hex1 : (g,n)≠(1,1)) (hex2 : (g,n)≠(2,0))

include Law hlabels hex1 hex2 in
theorem weightedShape_measurable (r : ℕ) (W C : ℝ) :
    Measurable (weightedShapeCount A T hcA β r W C) := by
  apply Finset.measurable_sum
  intro o _
  exact measurable_const.mul (Law hlabels hex1 hex2 r (T.cut o) (T.cut_stable o)
    (T.cut_connected o) (T.cut_euler o) W (fun _=>1) measurable_const).1

include T Law hlabels hex1 hex2 in
theorem truePool_measurable (K : ℕ) (W C : ℝ) :
    Measurable (fun X=>poolCount (B X) (hcA g n X) (l X) (β X) W C K) := by
  simp_rw [true_pool_eq_weighted_shapes A T hcA β K W C]
  exact Finset.measurable_sum _ (fun _ _=>weightedShape_measurable A T hcA β W0 Slices hg Law hlabels hex1 hex2 _ W C)

theorem oldWeighted_measurable (MI : MirzakhaniIntegration G H T) (r : ℕ) (W C : ℝ) :
    Measurable (oldWeightedCount T (r:=r) (g:=g) (n:=n) W C) := by
  apply Finset.measurable_sum
  intro o _
  exact measurable_const.mul (MI.orbitSum_measurable o (cutLengthTest r W) (cutLengthTest_measurable r W))

include Law hlabels hex1 hex2 in
theorem weightedShape_expectation_eq_old (MI : MirzakhaniIntegration G H T) (r : ℕ) (W C : ℝ) :
    (∫⁻X,weightedShapeCount A T hcA β r W C X ∂wpProbability G g n)=
      ∫⁻X,oldWeightedCount T (r:=r) W C X ∂wpProbability G g n := by
  unfold weightedShapeCount oldWeightedCount
  have hm (o : T.Orbit g n r) : Measurable (fun X=>(rootWeight (T.cut o) C:ℝ≥0∞)*
      trueShapeLengthSum A hcA β (T.cut o) W (fun _=>1) X) :=
    measurable_const.mul (true_shape_integral_eq_old A T hcA β W0 Slices hg Law hlabels hex1 hex2 MI o W).1
  have hn (o : T.Orbit g n r) : Measurable (fun X=>(rootWeight (T.cut o) C:ℝ≥0∞)*
      T.orbitSum o (cutLengthTest r W) X) :=
    measurable_const.mul (MI.orbitSum_measurable o _ (cutLengthTest_measurable r W))
  rw [lintegral_finsetSum _ (fun o _=>hm o),lintegral_finsetSum _ (fun o _=>hn o)]
  apply Finset.sum_congr rfl
  intro o _
  rw [lintegral_const_mul _
      (true_shape_integral_eq_old A T hcA β W0 Slices hg Law hlabels hex1 hex2 MI o W).1,
    lintegral_const_mul _ (MI.orbitSum_measurable o _ (cutLengthTest_measurable r W))]
  congr 1
  simp only [wpProbability,lintegral_smul_measure,smul_eq_mul,
    (true_shape_integral_eq_old A T hcA β W0 Slices hg Law hlabels hex1 hex2 MI o W).2]

def oldPoolCount (K : ℕ) (W C : ℝ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑r : PositiveCutSize K,oldWeightedCount T (r:=r.val.val) W C X

include Law hlabels hex1 hex2 in
theorem truePool_expectation_eq_old (MI : MirzakhaniIntegration G H T) (K : ℕ) (W C : ℝ) :
    (∫⁻X,poolCount (B X) (hcA g n X) (l X) (β X) W C K ∂wpProbability G g n)=
      ∫⁻X,oldPoolCount T K W C X ∂wpProbability G g n := by
  simp_rw [true_pool_eq_weighted_shapes A T hcA β K W C]
  unfold weightedPoolCount oldPoolCount
  rw [lintegral_finsetSum _ (fun r _=>weightedShape_measurable A T hcA β W0 Slices hg Law hlabels hex1 hex2 _ W C),
    lintegral_finsetSum _ (fun r _=>oldWeighted_measurable T MI _ W C)]
  exact Finset.sum_congr rfl (fun r _=>
    weightedShape_expectation_eq_old A T hcA β W0 Slices hg Law hlabels hex1 hex2 MI _ W C)

theorem oldPool_le_boundedFamily (K : ℕ) (W C : ℝ) (hg0 : K+Nat.ceil C+3≤g)
    (X : G.Moduli g n (fun _=>0)) :
    oldPoolCount T K W C X≤(K+1:ℕ)*boundedComplexCutFamilyCount T K W X := by
  unfold oldPoolCount
  calc
    _ ≤ ∑r : PositiveCutSize K,(K+1:ℕ)*
        (badCutFamilyCount T r.val.val W X+markedCutFamilyCount T r.val.val W X) := by
      apply Finset.sum_le_sum
      intro r _
      have hr:=r.val.isLt
      exact (oldWeighted_le_families T W C r.property (by omega) X).trans
        (mul_le_mul' (show ((r.val.val+1:ℕ):ℝ≥0∞)≤((K+1:ℕ):ℝ≥0∞) by
          exact_mod_cast (by omega : r.val.val+1≤K+1)) le_rfl)
    _ = _ := by
      rw [←Finset.mul_sum]
      congr 1
      exact positiveCutSize_sum_eq K (fun k=>badCutFamilyCount T k W X+markedCutFamilyCount T k W X)

include Law hlabels hex1 hex2 in
theorem truePool_expectation_le_boundedFamily (MI : MirzakhaniIntegration G H T)
    (K : ℕ) (W C : ℝ) (hg0 : K+Nat.ceil C+3≤g) :
    (∫⁻X,poolCount (B X) (hcA g n X) (l X) (β X) W C K ∂wpProbability G g n)≤
      (K+1:ℕ)*(∫⁻X,boundedComplexCutFamilyCount T K W X ∂wpProbability G g n) := by
  rw [truePool_expectation_eq_old A T hcA β W0 Slices hg Law hlabels hex1 hex2 MI K W C]
  exact (lintegral_mono (oldPool_le_boundedFamily T K W C hg0)).trans_eq
    (lintegral_const_mul _ (boundedComplexCutFamilyCount_measurable T MI K W))

end WP.V5.Stage1.TrueCutExpectation

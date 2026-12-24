import Papers.WP.Proof.Geometry.PlanarFirstMoment.Mean
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCurveTypes
import Papers.WP.Proof.RandomGeometry.CurveLengthMeasures

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar
open Set MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

/-- The original finite catalog of all primitive geodesics bounding a
planar side, with their physical (unscaled) length cutoff. -/
def shortPlanarFamily (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    Finset (H.Primitive g n X) :=
  (H.shortPrimitive X L).filter (IsPlanarPrimitive H)

def allPlanarCount (X : G.Moduli g n (fun _ => 0)) (L : ℝ) : ℕ :=
  (shortPlanarFamily H X L).card

lemma shortPlanarFamily_fiber (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k : ℕ) :
    (shortPlanarFamily H X L).filter (fun γ => planarPrimitiveCuspType H γ=k) =
      H.shortPlanar X k L := by
  ext γ
  simp only [shortPlanarFamily, Finset.mem_filter,H.mem_shortPrimitive,
    H.mem_shortPlanar]
  exact and_assoc.trans (and_congr_right fun _ => planarPrimitiveCuspType_spec H γ k)

/-- Exact all-allocation count, including k=n and literal unstable zeros.
No genus, collar or cutoff restriction is used in this finite partition. -/
theorem allPlanarCount_eq_sum (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    allPlanarCount H X L=∑k∈Finset.range (n+1),H.planarCount X k L := by
  unfold allPlanarCount
  rw [Finset.card_eq_sum_card_fiberwise (f:=planarPrimitiveCuspType H)
    (t:=Finset.range (n+1)) (fun γ hγ => ?_)]
  · simp_rw [shortPlanarFamily_fiber,H.planarCount_eq_card]
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (planarPrimitiveCuspType_le_cusps H γ (Finset.mem_filter.mp hγ).2))

lemma allPlanarCount_measurable (L : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => allPlanarCount H X L) := by
  simp_rw [allPlanarCount_eq_sum]
  exact Finset.measurable_sum _ (fun k _ => H.measurable_planarCount g n k L)

/-- This is the genuine original planar-subcatalog length measure, with
scale one; no separate random variable family is substituted. -/
def allPlanarLengthMeasure (X : G.Moduli g n (fun _ => 0)) : Measure ℝ :=
  curveLengthMeasure H X 1 (IsPlanarPrimitive H)

theorem allPlanarLengthMeasure_Iic (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    allPlanarLengthMeasure H X (Iic L)=(allPlanarCount H X L : ℝ≥0∞) := by
  rw [allPlanarLengthMeasure,curveLengthMeasure_Iic H X 1 (by norm_num)]
  simp only [div_one]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun γ => by
    simp only [shortPlanarFamily,Finset.mem_filter,H.mem_shortPrimitive]) |>.trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
lemma allPlanarCount_integrable (hg : 2≤g) (L : ℝ) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => (allPlanarCount H X L : ℝ))
      (wpProbability G g n) := by
  simp_rw [allPlanarCount_eq_sum,Nat.cast_sum]
  exact integrable_finsetSum _ (fun k _ => SinglePlanar.single_planar_integrable G T MI hg k L)

include T MI in
/-- Exact first moment of the complete actual planar curve count. All
original cusp allocations remain inside this finite sum of physical MI
integrals; in particular neither k=n nor overflow/unstable behavior is lost. -/
theorem all_planar_mean (hg : 2≤g) (L : ℝ) :
    (∫X : G.Moduli g n (fun _ => 0),(allPlanarCount H X L : ℝ) ∂wpProbability G g n)=
      ∑k∈Finset.range (n+1),
        if 2≤k then generalPlanarStarWindowCut P g n 1 (fun _ => k) (fun _ => Icc 0 L) else 0 := by
  simp_rw [allPlanarCount_eq_sum,Nat.cast_sum]
  rw [integral_finsetSum _ (fun k _ => SinglePlanar.single_planar_integrable G T MI hg k L)]
  exact Finset.sum_congr rfl (fun k _ => SinglePlanar.single_planar_mean_all_allocations G H T MI hg k L)

end WP.V5.Stage1.PositivePlanar

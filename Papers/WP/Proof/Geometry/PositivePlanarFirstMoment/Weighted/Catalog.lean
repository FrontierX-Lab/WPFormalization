import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Allocation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar.Weighted
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

/-- Literal finite sum over the original physical primitive curve catalog. -/
def typeSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (k : ℕ) (T : ℝ) (f : ℝ→M) : M :=
  ∑γ∈H.shortPlanar X k T,f (H.length γ)

def planarSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (T : ℝ) (f : ℝ→M) : M :=
  ∑γ∈shortPlanarFamily H X T,f (H.length γ)

/-- Full cusp-allocation partition of the actual weighted sum. -/
theorem planarSum_eq_sum {M : Type*} [AddCommMonoid M]
    (X : G.Moduli g n (fun _ => 0)) (T : ℝ) (f : ℝ→M) :
    planarSum H X T f=∑k∈Finset.range (n+1),typeSum H X k T f := by
  have hp : (shortPlanarFamily H X T : Set (H.Primitive g n X)).MapsTo
      (planarPrimitiveCuspType H) (Finset.range (n+1)) := by
    intro γ hγ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (planarPrimitiveCuspType_le_cusps H γ (Finset.mem_filter.mp hγ).2))
  unfold planarSum typeSum
  rw [←Finset.sum_fiberwise_of_maps_to hp]
  simp_rw [shortPlanarFamily_fiber]

/-- The unique actual one-tuple has exactly the original geodesic as its
coordinate; no additional orientation or labeling multiplicity is introduced. -/
def oneTupleEquiv (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (T : ℝ) :
    OrderedGeneralPlanarTuple (H:=H) X (fun _ : Fin 1 => k) T ≃
      {γ : H.Primitive g n X // γ∈H.shortPlanar X k T} where
  toFun γ := ⟨γ.val 0,γ.property.2 0⟩
  invFun γ := ⟨fun _ => γ.val,fun a b _ => Subsingleton.elim a b,fun _ => γ.property⟩
  left_inv γ := by
    apply Subtype.ext
    funext i
    exact congrArg γ.val (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- The cutoff is on the same physical length coordinate as the source.
It is not a restriction on the WP or FN measure. -/
def lengthTest (T : ℝ) (f : ℝ→ℝ≥0∞) (x : Fin 1→ℝ) : ℝ≥0∞ :=
  (Iic T).indicator f (x 0)

lemma lengthTest_measurable (T : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    Measurable (lengthTest T f) :=
  (hf.indicator measurableSet_Iic).comp (measurable_pi_apply 0)

lemma lengthTest_support (T : ℝ) (f : ℝ→ℝ≥0∞) (x : Fin 1→ℝ)
    (hx : ¬∀i,x i≤T) : lengthTest T f x=0 := by
  have hnot : ¬x 0≤T := by intro h;apply hx;intro i;simpa only [Subsingleton.elim i 0] using h
  exact indicator_of_notMem (show x 0∉Iic T from hnot) f

lemma tupleSum_eq_typeSum (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (T : ℝ)
    (f : ℝ→ℝ≥0∞) :
    generalPlanarTupleWindowSum (H:=H) X (fun _ : Fin 1 => k) T (lengthTest T f)=
      typeSum H X k T f := by
  unfold generalPlanarTupleWindowSum
  have he := (oneTupleEquiv H X k T).tsum_eq (fun γ => f (H.length γ.val))
  calc
    _ = ∑'γ : OrderedGeneralPlanarTuple (H:=H) X (fun _ : Fin 1 => k) T,
        f (H.length (γ.val 0)) := by
      apply tsum_congr
      intro γ
      have hlen := ((H.mem_shortPlanar X k T (γ.val 0)).mp (γ.property.2 0)).1
      exact indicator_of_mem (show H.length (γ.val 0)∈Iic T from hlen) f
    _ = ∑'γ : {γ : H.Primitive g n X // γ∈H.shortPlanar X k T},f (H.length γ.val) := he
    _ = _ := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype (H.shortPlanar X k T) (fun _ => Iff.rfl)
        (fun γ => f (H.length γ))).symm

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

/-- Literal weighted actual catalog equals the actual ordinary star sum at
ALL physical lengths. This is the previously missing weighted dictionary. -/
theorem typeSum_eq_star (hg : 1≤g) (X : G.Moduli g n (fun _ => 0))
    (k : ℕ) (L : ℝ) (f : ℝ→ℝ≥0∞) :
    typeSum H X k L f=generalPlanarStarWindowSum T g n 1 (fun _ => k) (lengthTest L f) X := by
  rw [←tupleSum_eq_typeSum H X k L f]
  exact SinglePlanar.single_planar_actual_star_sum T hg X _ L _ (lengthTest_support L f)

include T MI in
lemma typeSum_measurable (hg : 1≤g) (k : ℕ) (L : ℝ) (f : ℝ→ℝ≥0∞)
    (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => typeSum H X k L f) := by
  simp_rw [typeSum_eq_star H T hg]
  exact Measurable.tsum fun o => MI.orbitSum_measurable o.val _ (lengthTest_measurable L f hf)

include T MI in
lemma planarSum_measurable (hg : 1≤g) (L : ℝ) (f : ℝ→ℝ≥0∞)
    (hf : Measurable f) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => planarSum H X L f) := by
  simp_rw [planarSum_eq_sum]
  exact Finset.measurable_sum _ (fun k _ => typeSum_measurable H T MI hg k L f hf)

end WP.V5.Stage1.PositivePlanar.Weighted

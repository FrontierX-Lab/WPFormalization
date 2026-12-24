import Papers.WP.Proof.RandomGeometry.V5CuspOpening.MarkedOpeningTrialEnergy
import Papers.WP.Proof.Local.CoreCover.KleinIdealHulls
import Papers.WP.Proof.Local.AxisIntersection.Axial

/-! Joint Borel membership of the literal positive convex core. Compact
projection of finite convex combinations of actual axis points, before
taking the closure, avoids a measurable choice of endpoints or frames. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Set MeasureTheory Topology
open scoped Classical MatrixGroups UpperHalfPlane

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.BorderedWP WP.V5.Local.AxisIntersection WP.V5.Local.CoreCover
open WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut

private theorem mem_core_iff_klein_closed_convex (H : Subgroup PSL2) (z : ℍ) :
    z ∈ coreDomain H ↔ klein z ∈ closure (convexHull ℝ (klein '' axialUnion H)) := by
  let K := closure (convexHull ℝ (klein '' axialUnion H))
  let D := klein ⁻¹' K
  have hK : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hImg : klein '' D = K ∩ Metric.ball (0 : ℂ) 1 := by
    rw [show D = klein ⁻¹' K from rfl,image_preimage_eq_inter_range,← image_univ,klein_image_univ]
  have hD : GeodesicallyConvex D := by
    apply geodesicallyConvex_of_klein_convex
    rw [hImg]
    exact hK.inter (convex_ball _ _)
  constructor
  · intro hz
    exact hull_minimal _ D (isClosed_closure.preimage continuous_klein) hD
      (fun p hp => subset_closure (subset_convexHull ℝ _ ⟨p,hp,rfl⟩)) hz
  · intro hz
    have hCover : K ⊆ closure (klein '' coreDomain H) := by
      apply closure_minimal _ isClosed_closure
      apply convexHull_min _ (convex_klein_image _ (coreDomain_convex H)).closure
      exact (image_mono (hull_contains (axialUnion H))).trans subset_closure
    have hz' : z ∈ klein ⁻¹' closure (klein '' coreDomain H) := hCover hz
    rwa [klein_chart_openEmbedding.isOpenMap.preimage_closure_eq_closure_preimage continuous_klein,
      Set.preimage_image_eq _ klein_injective,(coreDomain_closed H).closure_eq] at hz'

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private def openingAxisCombinationNear (m k : ℕ) (a : Fin k → Deck R.val)
    (p : OpeningRepresentation R × ℍ) (b : (Fin k → ℍ) × (Fin k → ℝ)) : Prop :=
  (∀ i, b.1 i ∈ axisSet (p.1.val.hom (a i))) ∧
    (∀ i, 0 ≤ b.2 i) ∧ (∑ i, b.2 i) = 1 ∧
    dist (klein p.2) (∑ i, b.2 i • klein (b.1 i)) ≤ 1 / ((m:ℝ)+1)

private theorem isClosed_opening_axis_combination_near (m k : ℕ) (a : Fin k → Deck R.val) :
    IsClosed {q : (OpeningRepresentation R × ℍ) × ((Fin k → ℍ) × (Fin k → ℝ)) |
      openingAxisCombinationNear m k a q.1 q.2} := by
  let X := (OpeningRepresentation R × ℍ) × ((Fin k → ℍ) × (Fin k → ℝ))
  rw [show {q : X | openingAxisCombinationNear m k a q.1 q.2} =
      (⋂ i : Fin k, {q : X | q.2.1 i ∈ axisSet (q.1.1.val.hom (a i))}) ∩
      (⋂ i : Fin k, {q : X | 0 ≤ q.2.2 i}) ∩
      {q : X | (∑ i, q.2.2 i) = 1} ∩
      {q : X | dist (klein q.1.2) (∑ i, q.2.2 i • klein (q.2.1 i)) ≤ 1 / ((m:ℝ)+1)} by
    ext q
    simp only [openingAxisCombinationNear,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    tauto]
  have hW (i : Fin k) : Continuous (fun q : X => q.2.2 i) :=
    (continuous_apply i).comp continuous_snd.snd
  have hZ (i : Fin k) : Continuous (fun q : X => q.2.1 i) :=
    (continuous_apply i).comp continuous_snd.fst
  exact (((isClosed_iInter fun i => isClosed_axisSet_graph.preimage
      (((continuous_opening_deck_evaluation (a i)).comp continuous_fst.fst).prodMk
        (hZ i))).inter (isClosed_iInter fun i => isClosed_le continuous_const (hW i))).inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => hW i)) continuous_const)).inter
    (isClosed_le ((continuous_klein.comp continuous_fst.snd).dist
      (continuous_finsetSum _ (fun i _ => (hW i).smul (continuous_klein.comp (hZ i))))) continuous_const)

private theorem mem_opening_core_iff (p : OpeningRepresentation R × ℍ) :
    p.2 ∈ coreDomain p.1.val.hom.range ↔ ∀ m : ℕ, ∃ (k : ℕ) (a : Fin k → Deck R.val)
      (b : (Fin k → ℍ) × (Fin k → ℝ)), (∀ i, IsAxial (p.1.val.hom (a i))) ∧
        openingAxisCombinationNear m k a p b := by
  rw [mem_core_iff_klein_closed_convex,Metric.mem_closure_iff]
  constructor
  · intro h m
    obtain ⟨u,hu,hNear⟩ := h _ (by positivity : 0 < 1 / ((m:ℝ)+1))
    obtain ⟨J,hJ,w,y,hw,hSum,hy,hEq⟩ := mem_convexHull_iff_exists_fintype.mp hu
    let : Fintype J := hJ
    have hSample (j : J) : ∃ a : Deck R.val, ∃ z : ℍ,
        IsAxial (p.1.val.hom a) ∧ z ∈ axisSet (p.1.val.hom a) ∧ klein z = y j := by
      obtain ⟨z,hz,he⟩ := hy j
      obtain ⟨g,hg⟩ := mem_iUnion.mp hz
      obtain ⟨ha,hMin⟩ := mem_iUnion.mp hg
      obtain ⟨a,ha'⟩ := g.property
      exact ⟨a,z,ha' ▸ ha,ha' ▸ hMin,he⟩
    choose a z ha hz he using hSample
    let e := (Fintype.equivFin J).symm
    refine ⟨Fintype.card J,a ∘ e,(z ∘ e,w ∘ e),fun i => ha (e i),fun i => hz (e i),
      fun i => hw (e i),(e.sum_comp w).trans hSum,?_⟩
    change dist (klein p.2) (∑ i, w (e i) • klein (z (e i))) ≤ 1 / ((m:ℝ)+1)
    simp only [he]
    rw [e.sum_comp (fun j => w j • y j),hEq]
    exact hNear.le
  · intro h ε hε
    obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
    have hSmall : 1 / ((m:ℝ)+1) < ε := by
      exact (one_div_lt_one_div_of_lt (one_div_pos.mpr hε) (by linarith : 1/ε < (m:ℝ)+1)).trans_eq
        (one_div_one_div ε)
    obtain ⟨k,a,b,ha,hAxis,hW,hSum,hDist⟩ := h m
    refine ⟨∑ i, b.2 i • klein (b.1 i),?_,hDist.trans_lt hSmall⟩
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => hW i) hSum
    intro i _
    apply subset_convexHull ℝ _
    exact ⟨b.1 i,mem_iUnion.mpr ⟨⟨_,⟨a i,rfl⟩⟩,mem_iUnion.mpr ⟨ha i,hAxis i⟩⟩,rfl⟩

/-- The point and the positive group both vary. Each finite combination
uses the group's own axes in the same Klein disk. -/
theorem measurableSet_opening_core :
    MeasurableSet {p : OpeningRepresentation R × ℍ | p.2 ∈ coreDomain p.1.val.hom.range} := by
  let X := OpeningRepresentation R × ℍ
  let : DiscreteTopology (Deck R.val) := R.val.property.1
  rw [show {p : X | p.2 ∈ coreDomain p.1.val.hom.range} =
      ⋂ m : ℕ, ⋃ k : ℕ, ⋃ a : Fin k → Deck R.val, ⋃ j : ℕ,
        {p : X | ∀ i, IsAxial (p.1.val.hom (a i))} ∩
        {p : X | ∃ b ∈ compactCovering ((Fin k → ℍ) × (Fin k → ℝ)) j,
          openingAxisCombinationNear m k a p b} by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,mem_iUnion,mem_inter_iff]
    rw [mem_opening_core_iff]
    refine forall_congr' (fun m => ⟨?_,?_⟩)
    · rintro ⟨k,a,b,ha,hNear⟩
      obtain ⟨j,hj⟩ := exists_mem_compactCovering b
      exact ⟨k,a,j,ha,b,hj,hNear⟩
    · rintro ⟨k,a,j,ha,b,_,hNear⟩
      exact ⟨k,a,b,ha,hNear⟩]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro j
  refine MeasurableSet.inter ?_ (isClosed_exists_mem_compact _
    (isClosed_opening_axis_combination_near (R:=R) m k a) _
    (isCompact_compactCovering _ j)).measurableSet
  rw [show {p : X | ∀ i, IsAxial (p.1.val.hom (a i))} =
      ⋂ i : Fin k, {p : X | IsAxial (p.1.val.hom (a i))} by
    ext p
    simp only [mem_ofPred_eq,mem_iInter]]
  exact MeasurableSet.iInter fun i => measurableSet_isAxial.preimage
    (((continuous_opening_deck_evaluation (a i)).comp continuous_fst).measurable)

/-- The original convex core on each fixed-length marked slice. -/
theorem measurableSet_marked_opening_core :
    MeasurableSet {p : MarkedRepresentation P L × ℍ | p.2 ∈ coreDomain p.1.val.hom.range} := by
  change MeasurableSet ((fun p : MarkedRepresentation P L × ℍ =>
    (openingRepresentationOfMarked p.1,p.2)) ⁻¹'
      {p : OpeningRepresentation R × ℍ | p.2 ∈ coreDomain p.1.val.hom.range})
  exact measurableSet_opening_core.preimage
    ((continuous_opening_representation_of_marked.measurable.comp measurable_fst).prodMk measurable_snd)

end WP.V5.CuspOpening

import Papers.WP.Proof.Geometry.FiniteNativeGraphCW
import Papers.WP.Proof.Geometry.ActualHorocycleOpenCells
import Papers.WP.Proof.Geometry.ActualCoreBoundaryImage

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides
open WP.Topology.FiniteNativeGraph WP.Topology.FiniteCycleArcs

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})




/-- Actual zero-cell values, rather than an independently supplied abstract vertex carrier. -/
abbrev ActualCoreZeroIndex := ↥(actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf)

/-- One retained edge per actual side pair, and one arc per original ideal vertex. -/
abbrev ActualCoreEdgeIndex := actualUnorientedEdgeClasses Γ hf o F hD ⊕ ActualIdealIndex Γ o F hD

def actualCoreVertex (v : ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) :
    deepParabolicTruncation Γ δ :=
  ⟨v.val, actualTruncatedZeroSkeleton_subset_core Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut v.property⟩

def actualCoreNativeArc (e : ActualCoreEdgeIndex Γ o F hD hf) (t : I) :
    deepParabolicTruncation Γ δ := match e with
  | .inl c => ⟨actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c t,
      (retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
        (actualEdgeRepresentative Γ o F hD hf c) t).2.2⟩
  | .inr i => ⟨actualProjectedCutArc Γ o F hD P q δ hq hδ i t,
      (actualNativeCutArc_mem_L Γ o F hD P q δ hq hδ hf hpole hhigh hdisj hcut i t).2⟩

theorem actualCoreVertex_injective : Function.Injective
    (actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut) := by
  intro v w he
  exact Subtype.ext (congrArg (fun p : deepParabolicTruncation Γ δ => p.val) he)

theorem actualCoreVertex_range_iff (p : deepParabolicTruncation Γ δ) :
    p ∈ range (actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut) ↔
      p.val ∈ actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf := by
  constructor
  · rintro ⟨v, rfl⟩
    exact v.property
  · intro hp
    exact ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩

theorem continuous_actualCoreNativeArc (e : ActualCoreEdgeIndex Γ o F hD hf) :
    Continuous (actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e) := by
  cases e with
  | inl c => exact (continuous_actualProjectedRetainedArc Γ o F hD P q δ hq hδ hf c).subtype_mk _
  | inr i => exact (continuous_actualProjectedCutArc Γ o F hD P q δ hq hδ i).subtype_mk _

/-- All generic closed/open graph fibers are discharged on the ORIGINAL actual core. -/
theorem actualCoreNativeArc_fibers (e f : ActualCoreEdgeIndex Γ o F hD hf) (s t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e s =
      actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut f t) :
    e = f ∧ s = t := by
  have hp := congrArg Subtype.val he
  cases e with
  | inl c =>
    cases f with
    | inl d =>
      have h := actualProjectedRetainedArc_fibers Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut c d s t ht0 ht1 hp
      exact ⟨congrArg Sum.inl h.1, h.2⟩
    | inr i =>
      exact (actualProjectedRetainedCut_disjoint_open Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut c s t i ht0 ht1 hp).elim
  | inr i =>
    cases f with
    | inl c =>
      exact (actualProjectedCutRetained_disjoint_open Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut i s t c ht0 ht1 hp).elim
    | inr j =>
      have h := actualProjectedCutArc_fibers Γ o F hD P q δ hq hδ hf
        hpole hhigh hdisj i j s t ht0 ht1 hp
      exact ⟨congrArg Sum.inr h.1, h.2⟩

theorem actualCoreNativeArc_open_avoids_vertices (e : ActualCoreEdgeIndex Γ o F hD hf) (t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e t ∉
      range (actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut) := by
  rw [actualCoreVertex_range_iff]
  cases e with
  | inl c =>
    exact retainedArc_open_avoids_zero Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut _ t ht0 ht1
  | inr i =>
    exact actualProjectedCutArc_open_avoids_zero Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut i t ht0 ht1

theorem actualCoreNativeArc_endpoints (e : ActualCoreEdgeIndex Γ o F hD hf) :
    actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e 0 ∈
      range (actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut) ∧
    actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e 1 ∈
      range (actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut) := by
  rw [actualCoreVertex_range_iff, actualCoreVertex_range_iff]
  cases e with
  | inl c =>
    change OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf _ 0) ∈ _ ∧
      OrbitSurface.projection Γ (retainedSideArc Γ o F hD P q δ hq hδ hf _ 1) ∈ _
    constructor
    · erw [retainedSideArc_zero]
      exact retainedStart_projection_mem_zero Γ o F hD P q δ hq hδ hf _
    · erw [retainedSideArc_one]
      exact retainedFinish_projection_mem_zero Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut _
  | inr i => exact actualProjectedCutArc_endpoints_mem_zero Γ o F hD P q δ hq hδ hf i

variable (γ : ActualIdealIndex Γ o F hD → Γ)
variable (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
variable (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
  HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
  HyperbolicMargulis.inFrame (P i) (γ i) =
    -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
variable (hδe : δ < 1 / 8)

include γ hprim hform hδe in
theorem actualCoreNativeArc_mem_boundary (e : ActualCoreEdgeIndex Γ o F hD hf) (t : I) :
    actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e t ∈
      actualCoreBoundaryImage Γ o δ := by
  have hfront := frontier_actualTruncatedCell_eq_arc_ranges Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut γ hprim hform hδe
  cases e with
  | inl c =>
    refine ⟨retainedSideArc Γ o F hD P q δ hq hδ hf
      (actualEdgeRepresentative Γ o F hD hf c) t, ?_, rfl⟩
    rw [hfront]
    exact Or.inl (mem_iUnion.mpr ⟨_, t, rfl⟩)
  | inr i =>
    refine ⟨actualNativeCutArc Γ o F hD P q δ hq hδ i t, ?_, rfl⟩
    rw [hfront]
    exact Or.inr (mem_iUnion.mpr ⟨i, t, rfl⟩)

include γ hprim hform hδe in
theorem actualCoreVertex_mem_boundary (v : ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) :
    actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut v ∈
      actualCoreBoundaryImage Γ o δ := by
  obtain ⟨j, t, _, ht⟩ := projectedZero_represented_by_side_endpoints Γ o F hD P q δ hq hδ hf
    v.val v.property
  refine ⟨retainedSideArc Γ o F hD P q δ hq hδ hf j t, ?_, ht⟩
  rw [frontier_actualTruncatedCell_eq_arc_ranges Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut γ hprim hform hδe]
  exact Or.inl (mem_iUnion.mpr ⟨j, t, rfl⟩)

include γ hprim hform hδe in
/-- EXACT original boundary-image coverage, with selected side pairs rather than duplicate sides. -/
theorem actualCoreBoundary_native_cover :
    range (actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut) ∪
      ⋃ e, range (actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e) =
        actualCoreBoundaryImage Γ o δ := by
  apply subset_antisymm
  · rintro p (⟨v, rfl⟩ | hp)
    · exact actualCoreVertex_mem_boundary Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
        γ hprim hform hδe v
    · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp hp
      exact actualCoreNativeArc_mem_boundary Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
        γ hprim hform hδe e t
  · rintro p ⟨z, hz, hp⟩
    rw [frontier_actualTruncatedCell_eq_arc_ranges Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe] at hz
    apply Or.inr
    rcases hz with hz | hz
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hz
      obtain ⟨u, hu⟩ := projectedRetainedArc_covers_side Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut j _
        (retainedArc_mem_actualSide Γ o F hD P q δ hq hδ hf
          hpole hhigh havoid hdisj hcut j t)
      exact mem_iUnion.mpr ⟨.inl (actualUnorientedEdgeClass Γ hf o F hD j), u,
        Subtype.ext (hu.trans hp)⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨.inr i, t, Subtype.ext hp⟩

/-- A finite classical CW on the SAME actual full frontier image inside the original core.
All native graph hypotheses above are proved on these actual objects. -/
@[instance_reducible]
def actualCoreBoundaryCW : CWComplex (actualCoreBoundaryImage Γ o δ) :=
  finiteNativeGraphCW (actualCoreBoundaryImage Γ o δ)
    (actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)
    (actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)
    (actualCoreVertex_injective Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)
    (continuous_actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)
    (actualCoreNativeArc_endpoints Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)
    (actualCoreNativeArc_fibers Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)
    (actualCoreNativeArc_open_avoids_vertices Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut)
    (actualCoreBoundary_native_cover Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe)

theorem actualCoreBoundaryCW_finite :
    let _ : CWComplex (actualCoreBoundaryImage Γ o δ) :=
      actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe
    RelCWComplex.Finite (actualCoreBoundaryImage Γ o δ) := by
  exact finiteNativeGraphCW_finite _ _ _ _ _ _ _ _ _

/-- The actual finite/cut zero values and actual paired/native edges have their TRUE counts. -/
theorem actualCoreBoundaryCW_card :
    Nat.card ((actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe).cell 0) =
      Nat.card (Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf)) +
        Fintype.card (ActualIdealIndex Γ o F hD) ∧
    Nat.card ((actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe).cell 1) =
      actualUnorientedEdgeCount Γ hf o F hD + Fintype.card (ActualIdealIndex Γ o F hD) := by
  classical
  change Nat.card (ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) = _ ∧
    Nat.card (ActualCoreEdgeIndex Γ o F hD hf) = _
  constructor
  · have hc : Nat.card (ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) =
        (actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hc.trans (card_actualTruncatedZeroSkeleton_cycles Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut)
  · change Nat.card (actualUnorientedEdgeClasses Γ hf o F hD ⊕ ActualIdealIndex Γ o F hD) = _
    rw [Nat.card_sum]
    exact congrArg (Nat.card (actualUnorientedEdgeClasses Γ hf o F hD) + ·)
      (Nat.card_eq_fintype_card : Nat.card (ActualIdealIndex Γ o F hD) = _)

theorem actualCoreBoundaryCW_no_higher (n : ℕ) (hn : 2 ≤ n) :
    IsEmpty ((actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe).cell n) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change IsEmpty PEmpty
  infer_instance

/-- Every characteristic closed parameter is the actual projected original native arc. -/
theorem actualCoreBoundaryCW_native (e : ActualCoreEdgeIndex Γ o F hD hf) (t : I) :
    (actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe).map 1 e ![2 * (t : ℝ) - 1] =
      actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut e t := by
  exact finiteNativeGraphCW_native _ _ _ _ _ _ _ _ _ e t

/-- Zero characteristic maps are the SAME actual projected finite/cut values. -/
theorem actualCoreBoundaryCW_vertex (v : ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf) :
    (actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe).map 0 v ![] =
      actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut v := rfl

/-- Ordinary original inputs construct ONE actual small-depth finite boundary CW.
The same joint frame/depth configuration supplies every graph fact; none is a new input. -/
theorem exists_actual_core_boundary_CW
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < depthBound ∧ δ < 1 / 8 ∧
      ∃ c : CWComplex (actualCoreBoundaryImage Γ o δ),
        (let _ : CWComplex (actualCoreBoundaryImage Γ o δ) := c;
          RelCWComplex.Finite (actualCoreBoundaryImage Γ o δ)) ∧
        Nat.card (c.cell 0) = Nat.card (Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf)) +
          Fintype.card (ActualIdealIndex Γ o F hD) ∧
        Nat.card (c.cell 1) = actualUnorientedEdgeCount Γ hf o F hD +
          Fintype.card (ActualIdealIndex Γ o F hD) ∧
        (∀ n : ℕ, 2 ≤ n → IsEmpty (c.cell n)) := by
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, hδB, hδe, hγ, hcut, hhigh, havoid, hdisj, _, _⟩ :=
    exists_actual_retained_side_arcs Γ o F hD hf ho depthBound hBound
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hγ i).1).1
  have hform (i) := (hγ i).2
  let c := actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
    γ hprim hform hδe
  refine ⟨δ, hδ, hδB, hδe, c, ?_, ?_, ?_, ?_⟩
  · exact actualCoreBoundaryCW_finite Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe
  · exact (actualCoreBoundaryCW_card Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe).1
  · exact (actualCoreBoundaryCW_card Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe).2
  · exact actualCoreBoundaryCW_no_higher Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe

end WP.Geometry.HyperbolicDirichlet

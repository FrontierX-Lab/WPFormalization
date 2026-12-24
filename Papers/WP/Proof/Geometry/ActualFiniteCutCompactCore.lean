import Papers.WP.Proof.Geometry.ActualFiniteCutCompactProjection
import Papers.WP.Proof.Geometry.PrimitiveTailFrontier

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- A true positive depth below both the actual ambient cut-avoidance threshold
and the already-constructed piece tails' depth. -/
def finiteCutCoreDepth : ℝ :=
  min ((exists_uniform_cut_cusp_depth Δ F).choose / 2) (finiteCutCuspDepth Δ F z hz / 2)

lemma finiteCutCoreDepth_pos : 0 < finiteCutCoreDepth Δ F z hz := by
  have ha := (exists_uniform_cut_cusp_depth Δ F).choose_spec.1
  have hb := finiteCutCuspDepth_pos Δ F z hz
  exact lt_min (by positivity) (by positivity)

lemma finiteCutCoreDepth_le_tail :
    finiteCutCoreDepth Δ F z hz ≤ finiteCutCuspDepth Δ F z hz / 2 := min_le_right _ _

lemma finiteCutCoreDepth_lt_quarter : finiteCutCoreDepth Δ F z hz < 1 / 4 := by
  have he := finiteCutCuspDepth_lt_quarter Δ F z hz
  have hp := finiteCutCuspDepth_pos Δ F z hz
  exact (finiteCutCoreDepth_le_tail Δ F z hz).trans_lt (by linarith)

/-- Every original nonidentity e-horoball at the chosen actual core depth avoids the cuts. -/
lemma core_displacement_region_avoids_cut (γ : Δ) (hγ : γ ≠ 1) :
    displacementRegion γ (finiteCutCoreDepth Δ F z hz) ⊆ cutOpen Δ F := by
  have ha := (exists_uniform_cut_cusp_depth Δ F).choose_spec.1
  have hle : finiteCutCoreDepth Δ F z hz ≤ (exists_uniform_cut_cusp_depth Δ F).choose :=
    (min_le_left _ _).trans (by linarith)
  intro x hx
  apply (exists_uniform_cut_cusp_depth Δ F).choose_spec.2.2 γ hγ
  change dist x ((γ : SL(2, ℝ)) • x) < 2 * (exists_uniform_cut_cusp_depth Δ F).choose
  change dist x ((γ : SL(2, ℝ)) • x) < 2 * finiteCutCoreDepth Δ F z hz at hx
  linarith

/-- An actual ambient cusp whose horoball meets the actual closure belongs to the
same piece: cut avoidance recovers U, connectedness recovers the whole horoball,
and the original generator then truly preserves this component. -/
theorem ambient_core_cusp_meeting_piece (γ : primitiveParabolics Δ) (x : ℍ)
    (hxC : x ∈ pieceDomain Δ F z)
    (hx : x ∈ displacementRegion γ.val (finiteCutCoreDepth Δ F z hz)) :
    (γ.val : SL(2, ℝ)) ∈ pieceGroup Δ F z ∧
      displacementRegion γ.val (finiteCutCoreDepth Δ F z hz) ⊆ cutComponent Δ F z := by
  have hsub := core_displacement_region_avoids_cut Δ F z hz γ.val γ.property.1
  have hxU := (pieceDomain_inter_cutOpen Δ F z hz).subset ⟨hxC, hsub hx⟩
  obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Δ γ.val γ.property
  have hpre := parabolic_displacement_preconnected P γ.val q _ hq
    (finiteCutCoreDepth_pos Δ F z hz) hform
  have hwhole : displacementRegion γ.val (finiteCutCoreDepth Δ F z hz) ⊆ cutComponent Δ F z := by
    have hh := hpre.subset_connectedComponentIn hx hsub
    change displacementRegion γ.val _ ⊆ cutComponent Δ F z
    rw [cutComponent_eq_of_mem Δ F z x hxU]
    exact hh
  have hγx : γ.val • x ∈ displacementRegion γ.val (finiteCutCoreDepth Δ F z hz) := by
    change dist ((γ.val : SL(2, ℝ)) • x)
      ((γ.val : SL(2, ℝ)) • ((γ.val : SL(2, ℝ)) • x)) < _
    rw [(isometry_smul ℍ (γ.val : SL(2, ℝ))).dist_eq]
    exact hx
  exact ⟨Subgroup.mem_map.mpr ⟨γ.val,
    mem_pieceStabilizer_of_point Δ F z γ.val x hxU (hwhole hγx), rfl⟩, hwhole⟩

/-- The actual original ambient primitive generator remains primitive in the piece group. -/
def restrictAmbientCoreCusp (γ : primitiveParabolics Δ) (x : ℍ)
    (hxC : x ∈ pieceDomain Δ F z)
    (hx : x ∈ displacementRegion γ.val (finiteCutCoreDepth Δ F z hz)) :
    primitiveParabolics (pieceGroup Δ F z) :=
  ⟨⟨γ.val.val, (ambient_core_cusp_meeting_piece Δ F z hz γ x hxC hx).1⟩, by
    refine ⟨?_, γ.property.2.1, ?_⟩
    · intro he
      exact γ.property.1 (Subtype.ext (congrArg (fun a : pieceGroup Δ F z => a.val) he))
    · intro η n hn he
      apply γ.property.2.2 ⟨η.val, pieceGroup_le Δ F z η.property⟩ n hn
      exact Subtype.ext (congrArg (fun a : pieceGroup Δ F z => a.val) he)⟩

/-- Exact thin-part identification on the actual Q carrier, rather than only an
injection of selected cusp classes or separately chosen realizations. -/
theorem finiteCut_core_thin_iff (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    closedPieceAmbientMap Δ F z p ∈ parabolicThinPart Δ (finiteCutCoreDepth Δ F z hz) ↔
      p.val ∈ parabolicThinPart (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) := by
  let Γ := pieceGroup Δ F z
  obtain ⟨x, hxC, hxp⟩ := p.property
  constructor
  · intro hp
    have hxthin : OrbitSurface.projection Δ x ∈
        parabolicThinPart Δ (finiteCutCoreDepth Δ F z hz) := by
      change ambientMap Δ F z p.val ∈ _ at hp
      rw [← hxp, ambientMap_project] at hp
      exact hp
    obtain ⟨γ, hγ, hxγ⟩ := exists_primitive_small_mover_at_lift Δ _ x hxthin
    let η := restrictAmbientCoreCusp Δ F z hz ⟨γ, hγ⟩ x hxC hxγ
    exact ⟨x, hxp, η.val, η.property.1, η.property.2.1, hxγ⟩
  · rintro ⟨w, hwp, γ, hγ, ht, hw⟩
    let γΔ : Δ := ⟨γ.val, pieceGroup_le Δ F z γ.property⟩
    have hne : γΔ ≠ 1 := by
      intro he
      exact hγ (Subtype.ext (congrArg (fun a : Δ => a.val) he))
    refine ⟨w, ?_, γΔ, hne, ht, hw⟩
    change OrbitSurface.projection Δ w = ambientMap Δ F z p.val
    rw [← hwp, ambientMap_project]

/-- The actual compact core is the inverse image of the original ambient deep
truncation under the same intrinsic map; no core field is postulated. -/
def finiteCutCompactCore : Set (Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :=
  closedPieceAmbientMap Δ F z ⁻¹' deepParabolicTruncation Δ (finiteCutCoreDepth Δ F z hz)

/-- Its exact complement is the true intrinsic parabolic thin locus. -/
theorem finiteCutCompactCore_complement :
    (finiteCutCompactCore Δ F z hz)ᶜ =
      Subtype.val ⁻¹' parabolicThinPart (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) := by
  ext p
  change (¬ ¬ closedPieceAmbientMap Δ F z p ∈
    parabolicThinPart Δ (finiteCutCoreDepth Δ F z hz)) ↔ _
  rw [not_not]
  exact finiteCut_core_thin_iff Δ F z hz p

/-- The exact removed set is the union of the original intrinsic cusp regions. -/
theorem finiteCutCompactCore_cusp_complement :
    (finiteCutCompactCore Δ F z hz)ᶜ =
      ⋃ c : ParabolicCuspClass (pieceGroup Δ F z),
        Subtype.val ⁻¹' cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c := by
  rw [finiteCutCompactCore_complement, parabolicThinPart_eq_cuspClassRegions, preimage_iUnion]

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
include hf hs hd

/-- Compactness of the whole actual core follows from the proved proper projection
and only the original ambient finite area, including the empty-cut case. -/
theorem finiteCutCompactCore_compact : IsCompact (finiteCutCompactCore Δ F z hz) :=
  closedPieceAmbientMap_compact_preimage Δ F z hz hs hd _
    (isCompact_deepParabolicTruncation Δ hf _ (finiteCutCoreDepth_pos Δ F z hz))

/-- Every point outside the proved compact core lies on one of the same genuine
full signed closed tails already constructed on the same Q. No additional end is omitted. -/
theorem finiteCutCompactCore_tail_cover :
    (univ : Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) =
      finiteCutCompactCore Δ F z hz ∪
        ⋃ c : ParabolicCuspClass (pieceGroup Δ F z),
          range (finiteCutCuspTail Δ F z hz hf hs hd c) := by
  apply Subset.antisymm
  · intro p _
    by_cases hp : p ∈ finiteCutCompactCore Δ F z hz
    · exact Or.inl hp
    right
    have hc : p ∈ (finiteCutCompactCore Δ F z hz)ᶜ := hp
    rw [finiteCutCompactCore_cusp_complement] at hc
    obtain ⟨c, hpc⟩ := mem_iUnion.mp hc
    have hbig : p.val ∈ cuspClassRegionAt (pieceGroup Δ F z)
        (finiteCutCuspDepth Δ F z hz / 2) c := by
      rw [cuspClassRegionAt_representative] at hpc ⊢
      obtain ⟨x, hx, hxp⟩ := hpc
      refine ⟨x, ?_, hxp⟩
      have hle := finiteCutCoreDepth_le_tail Δ F z hz
      change dist x ((cuspClassPrimitive (pieceGroup Δ F z) c).val.val • x) < _ at hx ⊢
      linarith
    exact mem_iUnion.mpr ⟨c, (finiteCutCuspTail_range Δ F z hz hf hs hd c).symm.subset
      (subset_closure hbig)⟩
  · exact subset_univ _

/-- Compact core and a proved finite family of true unbounded tails jointly cover this same Q. -/
theorem finiteCutCompactCore_finite_tail_exhaustion :
    IsCompact (finiteCutCompactCore Δ F z hz) ∧
      Finite (ParabolicCuspClass (pieceGroup Δ F z)) ∧
      (univ : Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) =
        finiteCutCompactCore Δ F z hz ∪
          ⋃ c : ParabolicCuspClass (pieceGroup Δ F z),
            range (finiteCutCuspTail Δ F z hz hf hs hd c) :=
  ⟨finiteCutCompactCore_compact Δ F z hz hf hs hd,
    finite_finiteCutCuspClasses Δ F z hz hf, finiteCutCompactCore_tail_cover Δ F z hz hf hs hd⟩

end WP.Geometry.HyperbolicModel.FiniteCut

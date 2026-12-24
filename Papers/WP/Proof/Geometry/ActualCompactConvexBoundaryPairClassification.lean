import Papers.WP.Proof.Topology.FiniteCyclicBoundaryPairMoves
import Papers.WP.Proof.Geometry.ActualCompactConvexNoCrosscap
import Papers.WP.Proof.Topology.CanonicalOrientableBoundaryCircles
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts
import Papers.WP.Proof.Geometry.ActualCompactConvexPhysicalH2Zero
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Perfect
import Mathlib.Topology.DiscreteSubset

/-! Same canonical endpoint and physical boundary of the same actual compact convex quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.FiniteCyclicBoundaryPair

open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation SurfaceCellComplex NormalForm
open WP.Topology.PartialMatchingClassification
open Set

section Word
variable {A : Type} [Fintype A] (w : List (SignedDart A))

def wordOccurrence (i : Fin w.length) : (ofOneFaceWord w).BoundaryOccurrence :=
  (ofOneFaceWordOccurrenceEquiv w).symm ⟨PUnit.unit, i⟩

def wordIndex (o : (ofOneFaceWord w).BoundaryOccurrence) : Fin w.length :=
  (ofOneFaceWordMapOccurrence w o).2

theorem wordOccurrence_index (o : (ofOneFaceWord w).BoundaryOccurrence) :
    wordOccurrence w (wordIndex w o) = o := by
  apply (ofOneFaceWordOccurrenceEquiv w).injective
  unfold wordOccurrence
  rw [Equiv.apply_symm_apply]
  rfl

theorem wordIndex_occurrence (i : Fin w.length) : wordIndex w (wordOccurrence w i) = i := by
  change (ofOneFaceWordMapOccurrence w ((ofOneFaceWordOccurrenceEquiv w).symm _)).2 = i
  rw [ofOneFaceWordMapOccurrence_comap]

theorem wordOccurrence_edge (i : Fin w.length) :
    (wordOccurrence w i).edge = ofOneFaceWordEdgeEquiv w (edgeOfDart (w.get i)) := by
  have hh := ofOneFaceWordComapOccurrence_dart w ⟨PUnit.unit, i⟩
  change SignedDart.mapEquiv (Fintype.equivFin A) (w.get i) = (wordOccurrence w i).dart at hh
  rw [BoundaryOccurrence.edge, ← hh]
  cases w.get i <;> rfl

variable [DecidableEq A]

theorem wordOccurrence_boundary_iff (i : Fin w.length) :
    (ofOneFaceWord w).IsBoundaryEdge (wordOccurrence w i).edge ↔
      (w.map edgeOfDart).count (edgeOfDart (w.get i)) = 1 := by
  unfold IsBoundaryEdge
  rw [wordOccurrence_edge, ofOneFaceWord_edgeMultiplicity]

theorem word_freeBoundary_iff (vp : (ofOneFaceWord w).IsSurfaceValid)
    (x : (ofOneFaceWord w).PolygonalRealization vp) :
    x ∈ freeSideBoundary (ofOneFaceWord w) vp ↔
      ∃ i : Fin w.length, (w.map edgeOfDart).count (edgeOfDart (w.get i)) = 1 ∧
        ∃ t : unitInterval, x = (ofOneFaceWord w).polygonalMk vp
          (((ofOneFaceWord w).occurrenceSide (wordOccurrence w i)).point t) := by
  constructor
  · rintro ⟨o, ho, t, rfl⟩
    refine ⟨wordIndex w o, ?_, t, ?_⟩
    · rw [← wordOccurrence_boundary_iff, wordOccurrence_index]
      exact ho
    · rw [wordOccurrence_index]
  · rintro ⟨i, hi, t, rfl⟩
    exact ⟨wordOccurrence w i, (wordOccurrence_boundary_iff w i).mpr hi, t, rfl⟩

omit [DecidableEq A] in
/-- The enumerated finite word's actual side still has the same original uniform disk coordinate. -/
theorem wordCarrier_side (i : Fin w.length) (t : unitInterval) :
    oneFacePolygonalPreRealizationHomeomorph w
      (ofOneFaceWordPreHomeomorph w
        (((ofOneFaceWord w).occurrenceSide (wordOccurrence w i)).point t)) =
      Complex.ClosedUnitDisc.bdyPtOfReal (((i.val : ℝ) + t) / w.length) := by
  unfold wordOccurrence
  rw [ofOneFaceWordPreHomeomorph_occurrenceSide_point, ofOneFaceWordMapOccurrence_comap]
  exact oneFacePolygonalPreRealizationHomeomorph_sidePoint w i t

end Word

section Matching
variable {n : ℕ} (M : FiniteSideMatching n)
local instance : BEq M.Edge := instBEqOfDecidableEq

/-- The original mate fixed points, projected from their actual closed disk arcs. -/
def matchingFreeSideBoundary : Set (Quot M.relation) :=
  {x | ∃ i : Fin n, M.mate i = i ∧ ∃ t : unitInterval, x = Quot.mk _ (M.arc i t)}

theorem matching_count_one_iff (i : Fin n) :
    (M.word.map edgeOfDart).count (M.edge i) = 1 ↔ M.mate i = i := by
  rw [M.word_edge_count]
  have he : Finset.univ.filter (fun j : Fin n => M.edge j = M.edge i) = {i, M.mate i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.edge_eq_edge_iff,
      Finset.mem_insert, Finset.mem_singleton]
  rw [he]
  by_cases hm : M.mate i = i
  · simp [hm]
  · rw [Finset.card_pair (Ne.symm hm)]
    simp [hm]

theorem matching_word_side (hn : 0 < n) (i : Fin M.word.length) (t : unitInterval) :
    M.presentationRealizationHomeomorph hn
      (M.presentation.polygonalMk (M.presentation_valid hn)
        ((M.presentation.occurrenceSide (wordOccurrence M.word i)).point t)) =
      Quot.mk _ (M.arc (Fin.cast M.word_length i) t) := by
  rw [M.presentationRealizationHomeomorph_mk]
  change Quot.mk M.relation
    (oneFacePolygonalPreRealizationHomeomorph M.word
      (ofOneFaceWordPreHomeomorph M.word
        (((ofOneFaceWord M.word).occurrenceSide (wordOccurrence M.word i)).point t))) = _
  rw [wordCarrier_side]
  simp only [FiniteSideMatching.arc, M.word_length, Fin.val_cast]

theorem matching_freeBoundary_iff (hn : 0 < n)
    (x : M.presentation.PolygonalRealization (M.presentation_valid hn)) :
    x ∈ freeSideBoundary M.presentation (M.presentation_valid hn) ↔
      M.presentationRealizationHomeomorph hn x ∈ matchingFreeSideBoundary M := by
  change x ∈ freeSideBoundary (ofOneFaceWord M.word) _ ↔ _
  rw [word_freeBoundary_iff M.word]
  constructor
  · rintro ⟨i, hi, t, rfl⟩
    refine ⟨Fin.cast M.word_length i, ?_, t, matching_word_side M hn i t⟩
    have he : edgeOfDart (M.word.get i) = M.edge (Fin.cast M.word_length i) := by
      simp only [FiniteSideMatching.word, List.get_ofFn, FiniteSideMatching.edgeOfDart_dart]
    rw [he] at hi
    exact (matching_count_one_iff M _).mp hi
  · rintro ⟨i, hi, t, he⟩
    let j := Fin.cast M.word_length.symm i
    refine ⟨j, ?_, t, ?_⟩
    · have hcount := (matching_count_one_iff M i).mpr hi
      have hget : edgeOfDart (M.word.get j) = M.edge i := by
        simp only [FiniteSideMatching.word, List.get_ofFn, FiniteSideMatching.edgeOfDart_dart]
        rfl
      rwa [hget]
    · apply (M.presentationRealizationHomeomorph hn).injective
      exact he.trans (matching_word_side M hn j t).symm

end Matching

section Canonical
open WP.Topology.CanonicalOrientableBoundary

private theorem orientable_count_one_iff (p b : ℕ) (i : Corner p b) :
    ((orientableBoundaryWord p b).map edgeOfDart).count
        (edgeOfDart ((orientableBoundaryWord p b).get i)) = 1 ↔
      ∃ j : Fin b, i = B p b j 1 := by
  rw [map_edgeOfDart_eq_map_edgeName]
  change ((orientableBoundaryWord p b).map SignedDart.edgeName).count
    (SignedDart.edgeName ((orientableBoundaryWord p b).get i)) = 1 ↔ _
  rw [← wordEdgeOccurrences_card_eq_count_edgeName]
  have hi : i ∈ wordEdgeOccurrences (orientableBoundaryWord p b)
      (SignedDart.edgeName ((orientableBoundaryWord p b).get i)) := by
    rw [mem_wordEdgeOccurrences]
  constructor
  · intro hc
    cases he : SignedDart.edgeName ((orientableBoundaryWord p b).get i) with
    | a k => rw [he, orientableBoundaryWord_edge_occurrences] at hc; norm_num at hc
    | b k => rw [he, orientableBoundaryWord_edge_occurrences] at hc; norm_num at hc
    | c j => rw [he, orientableBoundaryWord_edge_occurrences] at hc; norm_num at hc
    | h j =>
        rw [he, orientableBoundaryWord_edgeOccurrences_h] at hi
        exact ⟨j, Finset.mem_singleton.mp hi⟩
  · rintro ⟨j, rfl⟩
    change (wordEdgeOccurrences _ (SignedDart.edgeName
      ((orientableBoundaryWord p b).get (orientableBoundaryPosition p b j 1)))).card = 1
    rw [orientableBoundaryWord_get_boundary_h_pos]
    exact orientableBoundaryWord_edge_occurrences p b (.h j)

theorem canonical_orientable_side (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (i : Corner p b) (t : unitInterval) :
    canonicalOrientableRealizationHomeomorph hvalid
      ((canonicalPresentation (.orientable p b)).polygonalMk
        (canonicalPresentation_isSurfaceValid (.orientable p b) hvalid)
        (((canonicalPresentation (.orientable p b)).occurrenceSide
          (wordOccurrence (orientableBoundaryWord p b) i)).point t)) =
      Quot.mk (OrientableRel p b) ((matching p b).arc i t) := by
  change Quot.mk (OrientableRel p b)
    (oneFacePolygonalPreRealizationHomeomorph (orientableBoundaryWord p b)
      (ofOneFaceWordPreHomeomorph (orientableBoundaryWord p b)
        (((ofOneFaceWord (orientableBoundaryWord p b)).occurrenceSide
          (wordOccurrence (orientableBoundaryWord p b) i)).point t))) = _
  rw [wordCarrier_side]
  rfl

theorem canonical_orientable_freeBoundary_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (x : (canonicalPresentation (.orientable p b)).PolygonalRealization
      (canonicalPresentation_isSurfaceValid (.orientable p b) hvalid)) :
    x ∈ freeSideBoundary (canonicalPresentation (.orientable p b))
        (canonicalPresentation_isSurfaceValid (.orientable p b) hvalid) ↔
      canonicalOrientableRealizationHomeomorph hvalid x ∈ freeSideSet p b := by
  change x ∈ freeSideBoundary (ofOneFaceWord (orientableBoundaryWord p b)) _ ↔ _
  rw [word_freeBoundary_iff (orientableBoundaryWord p b)]
  constructor
  · rintro ⟨i, hi, t, rfl⟩
    obtain ⟨j, rfl⟩ := (orientable_count_one_iff p b i).mp hi
    have hm : Quot.mk (OrientableRel p b) ((matching p b).arc (B p b j 1) t) ∈
        freeSideSet p b := Set.mem_iUnion.mpr ⟨j, t, rfl⟩
    exact (canonical_orientable_side p b hvalid (B p b j 1) t).symm ▸ hm
  · intro hx
    obtain ⟨j, t, ht⟩ := Set.mem_iUnion.mp hx
    refine ⟨B p b j 1, (orientable_count_one_iff p b _).mpr ⟨j, rfl⟩, t, ?_⟩
    apply (canonicalOrientableRealizationHomeomorph hvalid).injective
    exact ht.symm.trans (canonical_orientable_side p b hvalid (B p b j 1) t).symm

end Canonical

end WP.Topology.FiniteCyclicBoundaryPair

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open scoped UpperHalfPlane MatrixGroups
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology.FiniteCyclicBoundaryPair WP.Topology.StandardPolygonDisk

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)

/-- Actual closed projected faces that are physical, as subsets of the same original Q. -/
def physicalFaceImage : Set (Space Γ C) :=
  ⋃ j : {j : ProjectedFace Γ C o f // j.val ⊆ boundary Γ C}, j.val.val

omit [IsCancelSMul Γ ℍ] in
include hcompact hmodel in
theorem physicalFaceImage_closed : IsClosed (physicalFaceImage Γ C o f) := by
  apply isClosed_iUnion_of_finite
  intro j
  rw [← actualNativeArc_range Γ C o f hcompact hmodel j.val]
  exact (isCompact_range (actualNativeArc_continuous Γ C o f hcompact hmodel j.val)).isClosed

omit [IsCancelSMul Γ ℍ] in
include hInv hc hconv ho hgeo hcompact hmodel in
/-- Away from the actual finite vertex set, original boundary membership forces a physical face. -/
theorem boundary_nonvertex_mem_physicalFaceImage (y : Space Γ C) (hy : y ∈ boundary Γ C)
    (hyV : y ∉ actualVertexValues Γ C o f) : y ∈ physicalFaceImage Γ C o f := by
  have hsk := physical_boundary_subset_skeleton Γ C o hInv hc hy
  rw [← actualNativeArcs_cover Γ C o f hcompact hmodel] at hsk
  rcases hsk with ⟨v, hv⟩ | hj
  · exact False.elim (hyV (hv ▸ v.property))
  · obtain ⟨j, t, ht⟩ := Set.mem_iUnion.mp hj
    have ht0 : t ≠ 0 := by
      intro he
      obtain ⟨v, hv⟩ := (actualNativeArc_endpoints Γ C o f hcompact hmodel j).1
      exact hyV ((hv.trans ((congrArg (actualNativeArc Γ C o f hcompact hmodel j) he).symm.trans
        ht)) ▸ v.property)
    have ht1 : t ≠ 1 := by
      intro he
      obtain ⟨v, hv⟩ := (actualNativeArc_endpoints Γ C o f hcompact hmodel j).2
      exact hyV ((hv.trans ((congrArg (actualNativeArc Γ C o f hcompact hmodel j) he).symm.trans
        ht)) ▸ v.property)
    have hto : 0 < (t : ℝ) ∧ (t : ℝ) < 1 :=
      ⟨lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm)),
        lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))⟩
    let d := projectedFaceRep Γ C o f j
    let z := nativeFaceArc Γ C o f hcompact hmodel d t
    have hzB : z.val ∈ frontier C := by
      have hz := ht.symm ▸ hy
      change z.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at hz
      rwa [preimage_frontier Γ C hInv] at hz
    have hp : j.val ⊆ boundary Γ C := by
      rw [← projectedFaceRep_spec Γ C o f j]
      exact (projected_face_physical_iff Γ C o hInv hconv ho hgeo f hcompact hmodel d z
        (nativeFaceArc_open Γ C o f hcompact hmodel d t hto)).mpr hzB
    exact Set.mem_iUnion.mpr ⟨⟨j, hp⟩, (actualNativeArc_range Γ C o f hcompact hmodel j) ▸
      (show y ∈ Set.range (actualNativeArc Γ C o f hcompact hmodel j) from ⟨t, ht⟩)⟩

include hInv hc hconv ho hgeo hQ hcompact hmodel in
/-- The vertex cases follow from the true boundary circle, not from bare manifold invariance. -/
theorem physicalFaceImage_eq_boundary : physicalFaceImage Γ C o f = boundary Γ C := by
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact j.property hj
  · intro y hy
    by_contra hn
    obtain ⟨z, hz⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective ⟨y, hy⟩
    obtain ⟨P, ⟨s, hs⟩, hP⟩ := normalized_complete_boundary C hgeo z z.property
    obtain ⟨L, hL, _, e, he⟩ := exists_boundary_circle_homeomorph Γ C hInv hc hgeo hQ P hP
    have : Fact (0 < L) := ⟨hL⟩
    have : Infinite (Ico (0 : ℝ) (0 + L)) := Set.Ico.infinite (by simpa using hL)
    have : Infinite (AddCircle L) := Infinite.of_injective
      (AddCircle.equivIco L 0).symm (AddCircle.equivIco L 0).symm.injective
    let k : AddCircle L → Space Γ C := fun t => (e t).val.val
    have hk : Continuous k := continuous_subtype_val.comp
      (continuous_subtype_val.comp e.continuous)
    have hki : Function.Injective k := Subtype.val_injective.comp
      (Subtype.val_injective.comp e.injective)
    have hsY : k (s : AddCircle L) = y := by
      apply Subtype.ext
      exact (he s).trans ((congrArg (OrbitSurface.projection Γ) hs).trans
        (congrArg (fun q : boundary Γ C => q.val.val) hz))
    let U : Set (AddCircle L) := k ⁻¹' (physicalFaceImage Γ C o f)ᶜ
    have hU : IsOpen U :=
      (physicalFaceImage_closed Γ C o f hcompact hmodel).isOpen_compl.preimage hk
    have hsU : (s : AddCircle L) ∈ U := by change k (s : AddCircle L) ∉ _; rwa [hsY]
    have hInf : U.Infinite := Set.Infinite.of_accPt (hU.preperfect _ hsU)
    have hUV : U ⊆ k ⁻¹' (actualVertexValues Γ C o f : Set (Space Γ C)) := by
      intro t ht
      by_contra hv
      exact ht (boundary_nonvertex_mem_physicalFaceImage Γ C o hInv hc hconv ho hgeo
        f hcompact hmodel (k t) (e t).val.property hv)
    have hFin : (k ⁻¹' (actualVertexValues Γ C o f : Set (Space Γ C))).Finite :=
      (actualVertexValues Γ C o f).finite_toSet.preimage hki.injOn
    exact hInf (hFin.subset hUV)


variable (hcenter : klein o ∈ interior (affineRegion f))
variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
variable (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)

local notation "n" => Finset.card (affineVertices f)
local notation "M" => actualFiniteSideMatching Γ C o hInv hc hconv ho hgeo
  f hcompact hmodel hcenter
local notation "Φ" => actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF

include hInv hc hconv ho hgeo hcompact hmodel hcenter in
theorem actual_fixed_side_iff_physical (i : Fin n) :
    (M).mate i = i ↔ (cyclicProjectedIndex Γ C o f hcompact hcenter i).val ⊆ boundary Γ C := by
  constructor
  · intro hi
    by_contra hp
    have hs := (mem_actualSeamSet Γ C o f hcompact hcenter i).mpr hp
    exact (actual_seam_iff_mate_ne Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter i).mp hs hi
  · intro hp
    exact actualPartialMate_physical Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter i
      (fun hs => (mem_actualSeamSet Γ C o f hcompact hcenter i).mp hs hp)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem cyclicProjectedIndex_surjective :
    Function.Surjective (cyclicProjectedIndex Γ C o f hcompact hcenter) := by
  intro j
  obtain ⟨d, hd⟩ := projectedFace_rep_exists Γ C o f j
  let i := (cyclicTrueFaceEquiv f hcompact (klein o) hcenter).symm d
  refine ⟨i, Subtype.ext ?_⟩
  change projectedFace Γ C o f (cyclicTrueFace f hcompact (klein o) hcenter i) = j.val
  have he : cyclicTrueFace f hcompact (klein o) hcenter i = d :=
    (cyclicTrueFaceEquiv f hcompact (klein o) hcenter).apply_symm_apply d
  rwa [he]

private theorem boundaryPair_turn_twice (r : Bool) (t : unitInterval) :
    WP.Topology.RationalNativeGraph.turn r (WP.Topology.RationalNativeGraph.turn r t) = t := by
  cases r <;> simp [WP.Topology.RationalNativeGraph.turn, unitInterval.symm_symm]

include hInv hc hconv ho hgeo hQ hcompact hmodel hcenter e hF in
/-- Every fixed standard side is physical, and these SAME closed arcs cover all actual boundary. -/
theorem actual_fixed_side_projection_eq_boundary :
    {q : Space Γ C | ∃ i : Fin n, (M).mate i = i ∧ ∃ t : unitInterval, q = Φ ((M).arc i t)} =
      boundary Γ C := by
  apply Set.Subset.antisymm
  · rintro q ⟨i, hi, t, rfl⟩
    have hp := (actual_fixed_side_iff_physical Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter i).mp hi
    rw [← WP.Topology.StandardPolygonDisk.standardDiskArc_eq_matchingArc M,
      actualStandardDiskProjection_arc]
    apply hp
    rw [← actualNativeArc_range Γ C o f hcompact hmodel]
    exact Set.mem_range_self _
  · intro q hq
    have hh : q ∈ physicalFaceImage Γ C o f :=
      (physicalFaceImage_eq_boundary Γ C o hInv hc hconv ho hgeo hQ f hcompact hmodel).symm ▸ hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hh
    obtain ⟨i, hi⟩ := cyclicProjectedIndex_surjective Γ C o f hcompact hcenter j.val
    have ht : q ∈ Set.range (actualNativeArc Γ C o f hcompact hmodel j.val) :=
      (actualNativeArc_range Γ C o f hcompact hmodel j.val).symm ▸ hj
    obtain ⟨t, ht⟩ := ht
    let a := frontierReverse Γ C o hInv hc f hcompact hmodel
      (cyclicTrueFace f hcompact (klein o) hcenter i)
    let b := cyclicNativeReverse f hcompact (klein o) hcenter i
    let u := WP.Topology.RationalNativeGraph.turn b (WP.Topology.RationalNativeGraph.turn a t)
    refine ⟨i, (actual_fixed_side_iff_physical Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter i).mpr (by rw [hi]; exact j.property), u, ?_⟩
    rw [← WP.Topology.StandardPolygonDisk.standardDiskArc_eq_matchingArc M,
      actualStandardDiskProjection_arc, hi]
    change q = actualNativeArc Γ C o f hcompact hmodel j.val
      (WP.Topology.RationalNativeGraph.turn a
        (WP.Topology.RationalNativeGraph.turn b
          (WP.Topology.RationalNativeGraph.turn b (WP.Topology.RationalNativeGraph.turn a t))))
    rw [boundaryPair_turn_twice, boundaryPair_turn_twice]
    exact ht.symm

/-- The existing raw matching-to-actual-Q map, retaining the exact original disk triangle. -/
def actualMatchingBoundaryHomeomorph : Quot (M).relation ≃ₜ Space Γ C :=
  (actualMatchingRelationHomeomorph Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter).trans
    (actualPairedDiskHomeomorph Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF hI)

theorem actualMatchingBoundaryHomeomorph_mk (z : Complex.ClosedUnitDisc) :
    actualMatchingBoundaryHomeomorph Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter e hF hI (Quot.mk _ z) = Φ z := rfl

include hQ in
/-- Public same-Q bridge: actual physical boundary is precisely the fixed mate quotient subset. -/
theorem actual_matching_freeBoundary_iff (x : Quot (M).relation) :
    x ∈ matchingFreeSideBoundary M ↔
      actualMatchingBoundaryHomeomorph Γ C o hInv hc hconv ho hgeo
        f hcompact hmodel hcenter e hF hI x ∈ boundary Γ C := by
  rw [← actual_fixed_side_projection_eq_boundary Γ C o hInv hc hconv ho hgeo hQ
    f hcompact hmodel hcenter e hF]
  constructor
  · rintro ⟨i, hi, t, rfl⟩
    exact ⟨i, hi, t, actualMatchingBoundaryHomeomorph_mk Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter e hF hI _⟩
  · rintro ⟨i, hi, t, he⟩
    refine ⟨i, hi, t, ?_⟩
    apply (actualMatchingBoundaryHomeomorph Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter e hF hI).injective
    exact he.trans (actualMatchingBoundaryHomeomorph_mk Γ C o hInv hc hconv ho hgeo
      f hcompact hmodel hcenter e hF hI _).symm

include hQ in
/-- Same finite presentation, same actual qK/H/T construction, and the true physical boundary. -/
theorem actual_finite_cyclic_freeBoundary_iff
    (x : (M).presentation.PolygonalRealization
      ((M).presentation_valid (actual_matching_side_count_pos o f hcompact hcenter))) :
    x ∈ freeSideBoundary (M).presentation
        ((M).presentation_valid (actual_matching_side_count_pos o f hcompact hcenter)) ↔
      actualFiniteCyclicRealizationHomeomorph Γ C o hInv hc hconv ho hgeo
        f hcompact hmodel hcenter e hF hI x ∈ boundary Γ C :=
  (matching_freeBoundary_iff M (actual_matching_side_count_pos o f hcompact hcenter) x).trans
    (actual_matching_freeBoundary_iff Γ C o hInv hc hconv ho hgeo hQ
      f hcompact hmodel hcenter e hF hI _)

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Topology.FiniteCyclicBoundaryPair

open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation NormalForm
open WP.Topology.CanonicalOrientableBoundary
open Set _root_.Topology

theorem canonical_sphere_freeBoundary_empty
    (vp : (canonicalPresentation .sphere).IsSurfaceValid) :
    freeSideBoundary (canonicalPresentation .sphere) vp = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨o, ho, _t, _he⟩
  exact twoMonogon_not_isBoundaryEdge o.edge ho

private theorem component_card_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  have hf (y : Y) : IsConnected (h ⁻¹' {y}) := by
    have he : h ⁻¹' {y} = {h.symm y} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_singleton_iff.mpr (h.injective (hx.trans (h.apply_symm_apply y).symm))
      · rintro rfl
        exact h.apply_symm_apply y
    rw [he]
    exact isConnected_singleton
  exact Nat.card_congr (h.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hf).toEquiv

theorem boundary_component_count_of_pair {X : Type} [TopologicalSpace X] (B : Set X)
    (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (h : X ≃ₜ Quot (OrientableRel p b))
    (hh : ∀ x, x ∈ B ↔ h x ∈ freeSideSet p b) :
    b = Nat.card (ConnectedComponents B) := by
  let e : B ≃ₜ freeSideSet p b := h.subtype hh
  exact (freeSideComponents_card p b hvalid).symm.trans (component_card_homeomorph e).symm

end WP.Topology.FiniteCyclicBoundaryPair

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open scoped UpperHalfPlane MatrixGroups
open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation NormalForm
open WP.Topology.FiniteCyclicBoundaryPair WP.Topology.FiniteCyclicFaceOrientation
open WP.Topology.CanonicalOrientableBoundary WP.Topology.PartialMatchingClassification
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open Set Metric _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))

section AtModel
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
variable (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)

include hQ e hF hI in
/-- The literal constructed normalizer's SAME endpoint and a common actual-Q pair map. -/
theorem actualQuotient_normalizer_boundary_pair :
    let M := actualFiniteSideMatching Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
    let r := M.normalization (actual_matching_side_count_pos o f hcompact hcenter)
    match r.normalForm with
    | .sphere => ∃ _h : Space Γ C ≃ₜ SphereRepresentative,
        boundary Γ C = ∅ ∧ Nat.card (ConnectedComponents (boundary Γ C)) = 0
    | .orientable p b => (1 ≤ p ∨ 1 ≤ b) ∧
        ∃ h : Space Γ C ≃ₜ Quot (OrientableRel p b),
          (∀ x, x ∈ boundary Γ C ↔ h x ∈ freeSideSet p b) ∧
            b = Nat.card (ConnectedComponents (boundary Γ C))
    | .nonOrientable _ _ => False := by
  let M := actualFiniteSideMatching Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
  let hn := actual_matching_side_count_pos o f hcompact hcenter
  let F := actualFiniteCyclicRealizationHomeomorph Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hF hI
  change match (M.normalization hn).normalForm with
    | .sphere => _
    | .orientable p b => _
    | .nonOrientable k b => _
  generalize _hR : M.normalization hn = r
  obtain ⟨N, hN, hEq⟩ := r
  obtain ⟨K, hK⟩ := normalizationEquivalent_pair hEq
  have hCoherent := (normalizationEquivalent_coherent_iff hEq).mp (matching_coherent M)
  have hActual := actual_finite_cyclic_freeBoundary_iff Γ C o hInv hc hconv ho hgeo hQ
    f hcompact hmodel hcenter e hF hI
  cases N with
  | sphere =>
      refine ⟨F.symm.trans (K.trans canonicalSphereRealizationHomeomorph), ?_, ?_⟩
      · apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hs : F.symm x ∈ freeSideBoundary M.presentation (M.presentation_valid hn) :=
          (hActual _).mpr (by simpa only [F, Homeomorph.apply_symm_apply] using hx)
        have ht := (hK _).mp hs
        have hem := canonical_sphere_freeBoundary_empty
          (canonicalPresentation_isSurfaceValid .sphere hN)
        exact Set.notMem_empty _ (hem ▸ ht)
      · have hb : boundary Γ C = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hs : F.symm x ∈ freeSideBoundary M.presentation (M.presentation_valid hn) :=
            (hActual _).mpr (by simpa only [F, Homeomorph.apply_symm_apply] using hx)
          have ht := (hK _).mp hs
          have hem := canonical_sphere_freeBoundary_empty
            (canonicalPresentation_isSurfaceValid .sphere hN)
          exact Set.notMem_empty _ (hem ▸ ht)
        rw [hb]
        have : IsEmpty (ConnectedComponents (∅ : Set (Space Γ C))) :=
          ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
        exact Nat.card_of_isEmpty
  | orientable p b =>
      have hv : 1 ≤ p ∨ 1 ≤ b := hN
      let H := F.symm.trans (K.trans (canonicalOrientableRealizationHomeomorph hv))
      have hPair : ∀ x, x ∈ boundary Γ C ↔ H x ∈ freeSideSet p b := by
        intro x
        change x ∈ boundary Γ C ↔
          canonicalOrientableRealizationHomeomorph hv (K (F.symm x)) ∈ freeSideSet p b
        have hs : x ∈ boundary Γ C ↔
            F.symm x ∈ freeSideBoundary M.presentation (M.presentation_valid hn) := by
          simpa only [F, Homeomorph.apply_symm_apply] using (hActual (F.symm x)).symm
        exact hs.trans ((hK (F.symm x)).trans
          (canonical_orientable_freeBoundary_iff p b hv (K (F.symm x))))
      exact ⟨hv, H, hPair, boundary_component_count_of_pair (boundary Γ C) p b hv H hPair⟩
  | nonOrientable k b =>
      exact nonOrientable_not_coherent k b hN hCoherent

omit [Fintype ι] in
include hQ hInv hc hconv ho hgeo hcompact hmodel hcenter e hF hI in
/-- The common pair map comes from the actual matching's true normalization chain. -/
theorem actualQuotient_hasBoundaryPairRepresentative_at_model [Finite ι] :
    (∃ _h : Space Γ C ≃ₜ SphereRepresentative,
      boundary Γ C = ∅ ∧ Nat.card (ConnectedComponents (boundary Γ C)) = 0) ∨
    ∃ p b, (1 ≤ p ∨ 1 ≤ b) ∧ ∃ h : Space Γ C ≃ₜ Quot (OrientableRel p b),
      (∀ x, x ∈ boundary Γ C ↔ h x ∈ freeSideSet p b) ∧
        b = Nat.card (ConnectedComponents (boundary Γ C)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have ht := actualQuotient_normalizer_boundary_pair Γ C o hInv hc hconv ho hgeo hQ
    f hcompact hmodel hcenter e hF hI
  let M := actualFiniteSideMatching Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
  let r := M.normalization (actual_matching_side_count_pos o f hcompact hcenter)
  change match r.normalForm with
    | .sphere => _
    | .orientable p b => _
    | .nonOrientable _ _ => _ at ht
  cases hn : r.normalForm with
  | sphere =>
      rw [hn] at ht
      exact Or.inl ht
  | orientable p b =>
      rw [hn] at ht
      exact Or.inr ⟨p, b, ht⟩
  | nonOrientable k b =>
      rw [hn] at ht
      exact ht.elim

end AtModel

include hInv hc hconv ho hgeo hQ in
/-- Normal compact data construct the same actual Q pair map and boundary component count. -/
theorem compactConvex_hasBoundaryPairRepresentative :
    (∃ _h : Space Γ C ≃ₜ SphereRepresentative,
      boundary Γ C = ∅ ∧ Nat.card (ConnectedComponents (boundary Γ C)) = 0) ∨
    ∃ p b, (1 ≤ p ∨ 1 ≤ b) ∧ ∃ h : Space Γ C ≃ₜ Quot (OrientableRel p b),
      (∀ x, x ∈ boundary Γ C ↔ h x ∈ freeSideSet p b) ∧
        b = Nat.card (ConnectedComponents (boundary Γ C)) := by
  obtain ⟨G, P, _, _, f, hmodel, _⟩ :=
    exists_fundamental_affine_region Γ C o hInv hc hconv ho hgeo hQ
  have hcompact : IsCompact (affineRegion f) :=
    hmodel ▸ (fundamentalDomain_compact Γ C o hInv hQ).image continuous_klein
  have hcenter : klein o ∈ interior (affineRegion f) := by
    rw [← hmodel]
    change o ∈ klein ⁻¹' interior (klein '' fundamentalDomain Γ C o)
    rw [preimage_interior_klein_image]
    exact center_interior_fundamentalDomain Γ C o ho
  obtain ⟨e, hI, hF, _⟩ := exists_lifted_absoluteCW_at_model Γ C o hInv hc hconv ho hQ
    f hcompact hmodel
  exact actualQuotient_hasBoundaryPairRepresentative_at_model Γ C o hInv hc hconv ho hgeo hQ
    f hcompact hmodel hcenter e hF hI

end WP.Geometry.HyperbolicModel.ConvexDomain

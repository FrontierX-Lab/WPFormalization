import Papers.WP.Proof.Topology.FiniteCyclicFaceOrientationMoves
import Papers.WP.Proof.Geometry.ActualPairedDiskClassification

/-!
The original finite mate word is coherent. Its actual normalization chain therefore cannot
end at a nonorientable canonical word. No topological orientability assumption is supplied.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped BigOperators UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Topology.FiniteCyclicFaceOrientation

open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation SurfaceCellComplex
open WP.Topology.PartialMatchingClassification

theorem coeff_mapEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : List (SignedDart α)) (a : α) :
    coeff (w.map (SignedDart.mapEquiv e)) (e a) = coeff w a := by
  have h := coeff_relabel (EdgeRelabeling.ofEquiv e) w a
  rw [EdgeRelabeling.map_mapDart_ofEquiv] at h
  simpa [EdgeRelabeling.ofEquiv, sign] using h

theorem total_oneFaceWord {α : Type} [Fintype α] [DecidableEq α]
    (w : List (SignedDart α))
    (ε : (ofOneFaceWord w).Face → Bool) (a : α) :
    totalCoeff (ofOneFaceWord w) ε (ofOneFaceWordEdgeEquiv w a) =
      sign (ε 0) * coeff w a := by
  unfold totalCoeff
  have h (f : (ofOneFaceWord w).Face) :
      sign (ε f) * coeff ((ofOneFaceWord w).boundary f) (ofOneFaceWordEdgeEquiv w a) =
        sign (ε 0) * coeff w a := by
    rw [ofOneFaceWord_face_eq_zero w f, ofOneFaceWord_boundary_zero]
    change sign (ε 0) * coeff (w.map (SignedDart.mapEquiv (Fintype.equivFin α)))
      (Fintype.equivFin α a) = _
    rw [coeff_mapEquiv]
  simp_rw [h]
  simp [ofOneFaceWord]

theorem coherent_oneFaceWord {α : Type} [Fintype α] [DecidableEq α]
    (w : List (SignedDart α))
    (h : ∀ a, (w.map edgeOfDart).count a = 2 → coeff w a = 0) :
    Coherent (ofOneFaceWord w) := by
  refine ⟨fun _ => false, fun b hb => ?_⟩
  let a := (ofOneFaceWordEdgeEquiv w).symm b
  have ha : b = ofOneFaceWordEdgeEquiv w a :=
    ((ofOneFaceWordEdgeEquiv w).apply_symm_apply b).symm
  rw [ha, total_oneFaceWord]
  rw [ha, ofOneFaceWord_edgeMultiplicity] at hb
  rw [h a hb]
  exact mul_zero _

theorem dartCoeff_zero_of_edge_ne {α : Type*} [DecidableEq α]
    (d : SignedDart α) (a : α) (h : edgeOfDart d ≠ a) : dartCoeff d a = 0 := by
  cases d <;> simp_all [dartCoeff, edgeOfDart]

section Matching

variable {n : ℕ} (M : FiniteSideMatching n)

local instance : BEq M.Edge := instBEqOfDecidableEq

theorem mate_ne_of_count_two (a : M.Edge)
    (h : (M.word.map edgeOfDart).count a = 2) : M.mate a.val ≠ a.val := by
  intro hfix
  rw [M.word_edge_count] at h
  have hs : Finset.univ.filter (fun i : Fin n => M.edge i = a) = {a.val} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.edge_fiber,
      hfix, or_self, Finset.mem_singleton]
  rw [hs, Finset.card_singleton] at h
  omega

theorem matching_coeff_zero (a : M.Edge) (ha : M.mate a.val ≠ a.val) :
    coeff M.word a = 0 := by
  have hpos : M.dart a.val = .pos a := by
    rw [FiniteSideMatching.dart, ite_eq_left a.property, M.edge_representative]
  have hneg : M.dart (M.mate a.val) = .neg a := by
    rw [M.dart_mate a.val ha, hpos]
    rfl
  have hs : (∑ i ∈ ({a.val, M.mate a.val} : Finset (Fin n)), dartCoeff (M.dart i) a) =
      ∑ i : Fin n, dartCoeff (M.dart i) a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    apply dartCoeff_zero_of_edge_ne
    rw [M.edgeOfDart_dart]
    intro he
    exact hi (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (M.edge_fiber a i).mp he)
  rw [coeff, FiniteSideMatching.word, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def]
  rw [← hs, Finset.sum_pair (Ne.symm ha), hpos, hneg]
  simp [dartCoeff]

theorem matching_coherent : Coherent M.presentation :=
  coherent_oneFaceWord M.word (fun a ha =>
    matching_coeff_zero M a (mate_ne_of_count_two M a ha))

end Matching

theorem coeff_flatten {α : Type*} [DecidableEq α]
    (ws : List (List (SignedDart α))) (a : α) :
    coeff ws.flatten a = (ws.map (fun w => coeff w a)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.flatten_cons, coeff_append, List.map_cons, List.sum_cons, ih]

theorem nonOrientable_crosscap_coeff (k b : ℕ) (i : Fin k) :
    coeff (NormalForm.nonOrientableBoundaryWord k b) (.a i) = 2 := by
  simp only [NormalForm.nonOrientableBoundaryWord, coeff_append, coeff_flatten,
    List.map_ofFn, List.sum_ofFn]
  simp [NormalForm.nonOrientableCrosscapBlock, NormalForm.nonOrientableBoundaryBlock,
    coeff, dartCoeff, Finset.sum_add_distrib]

theorem nonOrientable_crosscap_multiplicity (k b : ℕ) (i : Fin k) :
    (NormalForm.canonicalPresentation (.nonOrientable k b)).edgeMultiplicity
      (ofOneFaceWordEdgeEquiv (NormalForm.nonOrientableBoundaryWord k b) (.a i)) = 2 := by
  change (ofOneFaceWord (NormalForm.nonOrientableBoundaryWord k b)).edgeMultiplicity _ = 2
  rw [ofOneFaceWord_edgeMultiplicity,
    map_edgeOfDart_eq_map_edgeName, ← wordEdgeOccurrences_card_eq_count_edgeName]
  exact NormalForm.nonOrientableBoundaryWord_edge_occurrences k b (.a i)

theorem nonOrientable_not_coherent (k b : ℕ) (hk : 1 ≤ k) :
    ¬Coherent (NormalForm.canonicalPresentation (.nonOrientable k b)) := by
  change ¬Coherent (ofOneFaceWord (NormalForm.nonOrientableBoundaryWord k b))
  rintro ⟨ε, hε⟩
  let i : Fin k := ⟨0, by omega⟩
  have h := hε _ (nonOrientable_crosscap_multiplicity k b i)
  rw [total_oneFaceWord,
    nonOrientable_crosscap_coeff] at h
  cases he : ε 0 <;> norm_num [sign, he] at h

/-- Any actual normalization chain of a coherent presentation has no crosscap endpoint. -/
theorem coherent_normalization_noCrosscap {P : ValidPresentation}
    (hP : Coherent P.presentation) (r : NormalizationResult P)
    (k b : ℕ) : r.normalForm ≠ .nonOrientable k b := by
  intro hN
  have hC := (normalizationEquivalent_coherent_iff r.equivalent).mp hP
  change Coherent r.normalForm.canonicalPresentation at hC
  have hk := r.admissible
  rw [hN] at hk hC
  exact nonOrientable_not_coherent k b hk hC

/-- This consumes the constructed normalizer and its real move-chain certificate. -/
theorem coherent_hasOrientableRepresentative (P : FiniteCyclicPresentation)
    (valid : P.IsSurfaceValid) (connected : P.IsConnected) (hC : Coherent P) :
    Nonempty (P.PolygonalRealization valid ≃ₜ SphereRepresentative) ∨
      ∃ p b, (1 ≤ p ∨ 1 ≤ b) ∧
        Nonempty (P.PolygonalRealization valid ≃ₜ Quot (OrientableRel p b)) := by
  obtain ⟨N, hN, hEq⟩ := normalizeConnectedToCanonical ⟨P, valid⟩ connected
  have hTarget := (normalizationEquivalent_coherent_iff hEq).mp hC
  change Coherent N.canonicalPresentation at hTarget
  obtain ⟨E⟩ := hEq.polygonallyEquivalent
  cases N with
  | sphere =>
      exact Or.inl ⟨E.trans NormalForm.canonicalSphereRealizationHomeomorph⟩
  | orientable p b =>
      have hvalid : 1 ≤ p ∨ 1 ≤ b := by
        simpa only [NormalForm.IsEvalAdmissible] using hN
      exact Or.inr ⟨p, b, hvalid,
        ⟨E.trans (NormalForm.canonicalOrientableRealizationHomeomorph hvalid)⟩⟩
  | nonOrientable k b =>
      exact False.elim (nonOrientable_not_coherent k b hN hTarget)

theorem matching_normalizer_noCrosscap {n : ℕ} (M : FiniteSideMatching n) (hn : 0 < n)
    (r : NormalizationResult ⟨M.presentation, M.presentation_valid hn⟩)
    (k b : ℕ) : r.normalForm ≠ .nonOrientable k b :=
  coherent_normalization_noCrosscap (matching_coherent M) r k b

end WP.Topology.FiniteCyclicFaceOrientation

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology.FiniteCyclicFaceOrientation
open LeanEval.Topology.ClassificationOfSurfaces

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)

section AtModel

variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)
variable (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)

omit [Fintype ι] in
include hInv hc hconv ho hgeo hcompact hmodel hcenter e hF hI in
/-- The original actual Q has a sphere or orientable canonical model, by its true move chain. -/
theorem actualQuotient_hasOrientableRepresentative_at_model [Finite ι] :
    Nonempty (Space Γ C ≃ₜ SphereRepresentative) ∨
      ∃ p b, (1 ≤ p ∨ 1 ≤ b) ∧ Nonempty (Space Γ C ≃ₜ Quot (OrientableRel p b)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let M := actualFiniteSideMatching Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
  let E := (actualFiniteCyclicRealizationHomeomorph Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hF hI).symm
  rcases coherent_hasOrientableRepresentative M.presentation
      (M.presentation_valid (actual_matching_side_count_pos o f hcompact hcenter))
      M.presentation_connected (matching_coherent M) with hs | ⟨p, b, hp, hb⟩
  · exact Or.inl (hs.map fun h => E.trans h)
  · exact Or.inr ⟨p, b, hp, hb.map fun h => E.trans h⟩

end AtModel

include hInv hc hconv ho hgeo in
/-- Normal compact geometric data construct all finite orientations and the actual normalizer. -/
theorem compactConvex_hasOrientableRepresentative (hQ : IsCompact (imageDomain Γ C)) :
    Nonempty (Space Γ C ≃ₜ SphereRepresentative) ∨
      ∃ p b, (1 ≤ p ∨ 1 ≤ b) ∧ Nonempty (Space Γ C ≃ₜ Quot (OrientableRel p b)) := by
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
  exact actualQuotient_hasOrientableRepresentative_at_model Γ C o hInv hc hconv ho hgeo
    f hcompact hmodel hcenter e hF hI

end WP.Geometry.HyperbolicModel.ConvexDomain

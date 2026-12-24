import Papers.WP.Proof.Topology.FiniteCyclicFreeSideBoundary
import Vendor.SurfaceClassification.FiniteCyclicNormalizationResult

/-! Genuine P2 side transport and pair homeomorphisms along actual normalization chains. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.FiniteCyclicBoundaryPair

open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation
open Set

/-- A side-by-side inverse formula and actual free-occurrence coverage suffice for a pair map. -/
private theorem preserves_of_inverse_sides {P Q : FiniteCyclicPresentation}
    {vp : P.IsSurfaceValid} {vq : Q.IsSurfaceValid}
    (h : P.PolygonalRealization vp ≃ₜ Q.PolygonalRealization vq)
    (m : P.BoundaryOccurrence → Q.BoundaryOccurrence)
    (hb : ∀ o, P.IsBoundaryEdge o.edge ↔ Q.IsBoundaryEdge (m o).edge)
    (hc : ∀ q, Q.IsBoundaryEdge q.edge → ∃ o, m o = q)
    (hs : ∀ o (t : unitInterval),
      h.symm (Q.polygonalMk vq ((Q.occurrenceSide (m o)).point t)) =
        P.polygonalMk vp ((P.occurrenceSide o).point t)) : Preserves h := by
  intro x
  constructor
  · rintro ⟨o, ho, t, rfl⟩
    refine ⟨m o, (hb o).mp ho, t, ?_⟩
    rw [← hs, h.apply_symm_apply]
  · rintro ⟨q, hq, t, he⟩
    obtain ⟨o, rfl⟩ := hc q hq
    refine ⟨o, (hb o).mpr hq, t, ?_⟩
    calc
      x = h.symm (h x) := (h.symm_apply_apply x).symm
      _ = h.symm (Q.polygonalMk vq ((Q.occurrenceSide (m o)).point t)) := congrArg h.symm he
      _ = P.polygonalMk vp ((P.occurrenceSide o).point t) := hs o t

private theorem p2_free_edge_old (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (q : (P2.split P cut).BoundaryOccurrence) (hq : (P2.split P cut).IsBoundaryEdge q.edge) :
    ∃ a : P.Edge, q.edge = a.castSucc := by
  have hn : q.edge ≠ P2.freshEdge P := by
    intro he
    unfold IsBoundaryEdge at hq
    rw [he, P2.edgeMultiplicity_split_freshEdge] at hq
    omega
  obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.mpr hn
  exact ⟨a, ha.symm⟩

theorem positive_p2_preserves (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hor : cut.face.orientation = false) (hl : 0 < cut.left.length)
    (hr : 0 < cut.right.length) (vp : P.IsSurfaceValid) :
    Preserves (P2.positiveRealizationHomeomorph P cut hor hl hr vp) := by
  apply preserves_of_inverse_sides _ (P2.positiveMapOccurrence P cut hor hl hr)
  · intro o
    rw [P2.positiveMapOccurrence_edge]
    unfold IsBoundaryEdge
    rw [P2.edgeMultiplicity_split_castSucc]
  · intro q hq
    obtain ⟨a, ha⟩ := p2_free_edge_old P cut q hq
    exact P2.exists_positiveMapOccurrence_eq_of_edge_castSucc P cut hor hl hr q a ha
  · intro o t
    change P2.positiveInvPreMap P cut hor hl hr vp
      (((P2.split P cut).occurrenceSide (P2.positiveMapOccurrence P cut hor hl hr o)).point t) = _
    exact P2.positiveInvPreMap_mapOccurrence_side P cut hor hl hr vp o t

theorem positive_p2_pair (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hor : cut.face.orientation = false) (hl : 0 < cut.left.length)
    (hr : 0 < cut.right.length) (vp : P.IsSurfaceValid) :
    PairEquivalent P (P2.split P cut) vp (P2.split_isSurfaceValid P cut vp) :=
  ⟨P2.positiveRealizationHomeomorph P cut hor hl hr vp,
    positive_p2_preserves P cut hor hl hr vp⟩

theorem nondegenerate_p2_pair (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hl : 0 < cut.left.length) (hr : 0 < cut.right.length) (vp : P.IsSurfaceValid) :
    PairEquivalent P (P2.split P cut) vp (P2.split_isSurfaceValid P cut vp) := by
  cases hor : cut.face.orientation
  · exact positive_p2_pair P cut hor hl hr vp
  · have hf : cut.flip.face.orientation = false := by
      simp [P2Cut.flip, OrientedFace.flip, hor]
    have hfl : 0 < cut.flip.left.length := by simpa [P2Cut.flip, inverseWord] using hr
    have hfr : 0 < cut.flip.right.length := by simpa [P2Cut.flip, inverseWord] using hl
    exact (positive_p2_pair P cut.flip hf hfl hfr vp).trans
      (signed_pair (P2.flipSignedPresentationIso P cut)
        (P2.split_isSurfaceValid P cut.flip vp) (P2.split_isSurfaceValid P cut vp))

theorem right_degenerate_p2_preserves (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hor : cut.face.orientation = false) (hl : cut.left = [])
    (hr : 0 < cut.right.length) (vp : P.IsSurfaceValid) :
    Preserves (P2.rightDegenerateRealizationHomeomorph P cut hor hl hr vp) := by
  apply preserves_of_inverse_sides _ (P2.rightDegenerateMapOccurrence P cut hor hl hr)
  · intro o
    rw [P2.rightDegenerateMapOccurrence_edge]
    unfold IsBoundaryEdge
    rw [P2.edgeMultiplicity_split_castSucc]
  · intro q hq
    obtain ⟨a, ha⟩ := p2_free_edge_old P cut q hq
    exact P2.exists_rightDegenerateMapOccurrence_eq_of_edge_castSucc P cut hor hl hr q a ha
  · intro o t
    change P2.rightDegenerateInvPreMap P cut hor hl hr vp
      (((P2.split P cut).occurrenceSide
        (P2.rightDegenerateMapOccurrence P cut hor hl hr o)).point t) = _
    exact P2.rightDegenerateInvPreMap_mapOccurrence_side P cut hor hl hr vp o t

theorem right_degenerate_p2_pair (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hor : cut.face.orientation = false) (hl : cut.left = [])
    (hr : 0 < cut.right.length) (vp : P.IsSurfaceValid) :
    PairEquivalent P (P2.split P cut) vp (P2.split_isSurfaceValid P cut vp) :=
  ⟨P2.rightDegenerateRealizationHomeomorph P cut hor hl hr vp,
    right_degenerate_p2_preserves P cut hor hl hr vp⟩

theorem positive_one_sided_p2_pair (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hor : cut.face.orientation = false)
    (hone : (cut.left = [] ∧ 0 < cut.right.length) ∨ (0 < cut.left.length ∧ cut.right = []))
    (vp : P.IsSurfaceValid) :
    PairEquivalent P (P2.split P cut) vp (P2.split_isSurfaceValid P cut vp) := by
  rcases hone with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact right_degenerate_p2_pair P cut hor hl hr vp
  · have hs : cut.swap.face.orientation = false := by simpa [P2Cut.swap] using hor
    have hsl : cut.swap.left = [] := by simpa [P2Cut.swap] using hr
    have hsr : 0 < cut.swap.right.length := by simpa [P2Cut.swap] using hl
    exact (right_degenerate_p2_pair P cut.swap hs hsl hsr vp).trans
      (signed_pair (P2.swapSignedPresentationIso P cut)
        (P2.split_isSurfaceValid P cut.swap vp) (P2.split_isSurfaceValid P cut vp))

theorem one_sided_p2_pair (P : FiniteCyclicPresentation) (cut : P2Cut P)
    (hone : (cut.left = [] ∧ 0 < cut.right.length) ∨ (0 < cut.left.length ∧ cut.right = []))
    (vp : P.IsSurfaceValid) :
    PairEquivalent P (P2.split P cut) vp (P2.split_isSurfaceValid P cut vp) := by
  cases hor : cut.face.orientation
  · exact positive_one_sided_p2_pair P cut hor hone vp
  · have hf : cut.flip.face.orientation = false := by
      simp [P2Cut.flip, OrientedFace.flip, hor]
    have hfOne : (cut.flip.left = [] ∧ 0 < cut.flip.right.length) ∨
        (0 < cut.flip.left.length ∧ cut.flip.right = []) := by
      rcases hone with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · right
        exact ⟨by simpa [P2Cut.flip, inverseWord] using hr,
          by simp [P2Cut.flip, inverseWord, hl]⟩
      · left
        exact ⟨by simp [P2Cut.flip, inverseWord, hr],
          by simpa [P2Cut.flip, inverseWord] using hl⟩
    exact (positive_one_sided_p2_pair P cut.flip hf hfOne vp).trans
      (signed_pair (P2.flipSignedPresentationIso P cut)
        (P2.split_isSurfaceValid P cut.flip vp) (P2.split_isSurfaceValid P cut vp))

theorem subdivisionStep_pair {P Q : FiniteCyclicPresentation} (h : SubdivisionStep P Q)
    (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid) : PairEquivalent P Q vp vq := by
  rcases h with ⟨e⟩ | h | h
  · exact signed_pair e.some vp vq
  · obtain ⟨a, ⟨e⟩⟩ := h
    exact (p1_pair P a vp).trans (signed_pair e (P1.expand_isSurfaceValid P a vp) vq)
  · rcases h with ⟨cut, hc | he, ⟨e⟩⟩
    · obtain ⟨hl, hr⟩ := (P2Cut.isNondegenerate_iff_lengths_pos cut).mp hc
      exact (nondegenerate_p2_pair P cut hl hr vp).trans
        (signed_pair e (P2.split_isSurfaceValid P cut vp) vq)
    · exact False.elim (he.not_isSurfaceValid vp)

theorem subdivides_pair {P Q : FiniteCyclicPresentation} (h : Subdivides P Q)
    (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid) : PairEquivalent P Q vp vq := by
  induction h with
  | refl => exact PairEquivalent.refl P vp
  | @tail R Q hPR hstep ih =>
      let vr : R.IsSurfaceValid := Subdivides.isSurfaceValid hPR vp
      exact (ih vr).trans (subdivisionStep_pair hstep vr vq)

theorem commonSubdivision_pair {P Q : FiniteCyclicPresentation} (h : HasCommonSubdivision P Q)
    (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid) : PairEquivalent P Q vp vq := by
  obtain ⟨R, hp, hq⟩ := h
  let vr := Subdivides.isSurfaceValid hp vp
  exact (subdivides_pair hp vp vr).trans (subdivides_pair hq vq vr).symm

theorem normalizationStep_pair {P Q : ValidPresentation} (h : NormalizationStep P Q) :
    PairEquivalent P.presentation Q.presentation P.valid Q.valid := by
  cases h with
  | commonSubdivision hs => exact commonSubdivision_pair hs P.valid Q.valid
  | unoriented hs =>
      rcases hs with ⟨e⟩ | ⟨e⟩
      · exact unoriented_pair e.some P.valid Q.valid
      · exact (unoriented_pair e.some Q.valid P.valid).symm
  | oneSidedP2 cut hs => exact one_sided_p2_pair P.presentation cut hs P.valid

/-- Reconstruct a common pair homeomorphism from the same real move-chain certificate. -/
theorem normalizationEquivalent_pair {P Q : ValidPresentation} (h : NormalizationEquivalent P Q) :
    PairEquivalent P.presentation Q.presentation P.valid Q.valid := by
  induction h with
  | rel _ _ hs => exact normalizationStep_pair hs
  | refl P => exact PairEquivalent.refl P.presentation P.valid
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hp hq => exact hp.trans hq

theorem normalizationResult_pair {P : ValidPresentation} (r : NormalizationResult P) :
    PairEquivalent P.presentation r.normalForm.canonicalPresentation P.valid
      (r.normalForm.canonicalPresentation_isSurfaceValid r.admissible) :=
  normalizationEquivalent_pair r.equivalent

end WP.Topology.FiniteCyclicBoundaryPair

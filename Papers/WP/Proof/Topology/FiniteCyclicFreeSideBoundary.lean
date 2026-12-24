import Vendor.SurfaceClassification.FiniteCyclicNormalization

/-! Actual free-side quotient subsets and explicit signed/unoriented/P1 pair homeomorphisms. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.FiniteCyclicBoundaryPair

open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation
open Set

/-- The actual images of all multiplicity-one closed sides, with both endpoints included. -/
def freeSideBoundary (P : FiniteCyclicPresentation) (valid : P.IsSurfaceValid) :
    Set (P.PolygonalRealization valid) :=
  {x | ∃ o : P.BoundaryOccurrence, P.IsBoundaryEdge o.edge ∧ ∃ t : unitInterval,
    x = P.polygonalMk valid ((P.occurrenceSide o).point t)}

/-- A mathematical comparison goal, not new data accepted in lieu of its proof. -/
def Preserves {P Q : FiniteCyclicPresentation} {vp : P.IsSurfaceValid} {vq : Q.IsSurfaceValid}
    (h : P.PolygonalRealization vp ≃ₜ Q.PolygonalRealization vq) : Prop :=
  ∀ x, x ∈ freeSideBoundary P vp ↔ h x ∈ freeSideBoundary Q vq

def PairEquivalent (P Q : FiniteCyclicPresentation) (vp : P.IsSurfaceValid)
    (vq : Q.IsSurfaceValid) : Prop :=
  ∃ h : P.PolygonalRealization vp ≃ₜ Q.PolygonalRealization vq, Preserves h

theorem Preserves.symm {P Q : FiniteCyclicPresentation} {vp : P.IsSurfaceValid}
    {vq : Q.IsSurfaceValid} {h : P.PolygonalRealization vp ≃ₜ Q.PolygonalRealization vq}
    (hh : Preserves h) : Preserves h.symm := by
  intro y
  simpa only [Homeomorph.apply_symm_apply] using (hh (h.symm y)).symm

theorem Preserves.trans {P Q R : FiniteCyclicPresentation} {vp : P.IsSurfaceValid}
    {vq : Q.IsSurfaceValid} {vr : R.IsSurfaceValid}
    {h : P.PolygonalRealization vp ≃ₜ Q.PolygonalRealization vq}
    {k : Q.PolygonalRealization vq ≃ₜ R.PolygonalRealization vr}
    (hh : Preserves h) (hk : Preserves k) : Preserves (h.trans k) :=
  fun x => (hh x).trans (hk (h x))

theorem PairEquivalent.refl (P : FiniteCyclicPresentation) (vp : P.IsSurfaceValid) :
    PairEquivalent P P vp vp := ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩

theorem PairEquivalent.symm {P Q : FiniteCyclicPresentation} {vp : P.IsSurfaceValid}
    {vq : Q.IsSurfaceValid} (h : PairEquivalent P Q vp vq) : PairEquivalent Q P vq vp := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, he.symm⟩

theorem PairEquivalent.trans {P Q R : FiniteCyclicPresentation} {vp : P.IsSurfaceValid}
    {vq : Q.IsSurfaceValid} {vr : R.IsSurfaceValid}
    (h : PairEquivalent P Q vp vq) (k : PairEquivalent Q R vq vr) : PairEquivalent P R vp vr := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨e.trans f, he.trans hf⟩

theorem signed_preserves {P Q : FiniteCyclicPresentation} (e : SignedPresentationIso P Q)
    (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid) :
    Preserves (e.realizationHomeomorph vp vq) := by
  let h := e.realizationHomeomorph vp vq
  intro x
  constructor
  · rintro ⟨o, hb, t, rfl⟩
    refine ⟨e.mapOccurrence vq o, ?_, t, ?_⟩
    · rw [e.mapOccurrence_edge]
      exact (e.isBoundaryEdge_iff o.edge).mp hb
    · change Q.polygonalMk vq (e.preHomeomorph ((P.occurrenceSide o).point t)) = _
      rw [e.preHomeomorph_occurrenceSide_point vq]
  · rintro ⟨o, hb, t, he⟩
    let u := (e.occurrenceEquiv vq).symm o
    have hu : P.IsBoundaryEdge u.edge := by
      apply (e.isBoundaryEdge_iff u.edge).mpr
      rw [e.occurrenceEquiv_symm_edge]
      exact hb
    refine ⟨u, hu, t, ?_⟩
    calc
      x = h.symm (h x) := (h.symm_apply_apply x).symm
      _ = h.symm (Q.polygonalMk vq ((Q.occurrenceSide o).point t)) := congrArg h.symm he
      _ = P.polygonalMk vp (e.preHomeomorph.symm ((Q.occurrenceSide o).point t)) := rfl
      _ = P.polygonalMk vp ((P.occurrenceSide u).point t) := by
        rw [e.preHomeomorph_symm_occurrenceSide_point vq]

theorem signed_pair {P Q : FiniteCyclicPresentation} (e : SignedPresentationIso P Q)
    (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid) : PairEquivalent P Q vp vq :=
  ⟨e.realizationHomeomorph vp vq, signed_preserves e vp vq⟩

theorem unoriented_preserves {P Q : FiniteCyclicPresentation}
    (e : UnorientedPresentationIso P Q) (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid) :
    Preserves (e.realizationHomeomorph vp vq) := by
  let h := e.realizationHomeomorph vp vq
  intro x
  constructor
  · rintro ⟨o, hb, t, rfl⟩
    refine ⟨e.mapOccurrence vq o, ?_, e.sideParameter o.1 t, ?_⟩
    · rw [e.mapOccurrence_edge]
      exact (e.isBoundaryEdge_iff o.edge).mp hb
    · change Q.polygonalMk vq (e.preHomeomorph ((P.occurrenceSide o).point t)) = _
      rw [e.preHomeomorph_occurrenceSide_point vq]
  · rintro ⟨o, hb, t, he⟩
    let u := (e.occurrenceEquiv vq).symm o
    have hu : P.IsBoundaryEdge u.edge := by
      apply (e.isBoundaryEdge_iff u.edge).mpr
      have hm : (e.mapOccurrence vq u).edge = o.edge :=
        congrArg BoundaryOccurrence.edge (e.mapOccurrence_occurrenceEquiv_symm vq o)
      rw [e.mapOccurrence_edge] at hm
      exact hm ▸ hb
    refine ⟨u, hu, e.sideParameter u.1 t, ?_⟩
    calc
      x = h.symm (h x) := (h.symm_apply_apply x).symm
      _ = h.symm (Q.polygonalMk vq ((Q.occurrenceSide o).point t)) := congrArg h.symm he
      _ = P.polygonalMk vp (e.preHomeomorph.symm ((Q.occurrenceSide o).point t)) := rfl
      _ = P.polygonalMk vp ((P.occurrenceSide u).point (e.sideParameter u.1 t)) := by
        rw [e.preHomeomorph_symm_occurrenceSide_point vq]

theorem unoriented_pair {P Q : FiniteCyclicPresentation} (e : UnorientedPresentationIso P Q)
    (vp : P.IsSurfaceValid) (vq : Q.IsSurfaceValid) : PairEquivalent P Q vp vq :=
  ⟨e.realizationHomeomorph vp vq, unoriented_preserves e vp vq⟩

private theorem expanded_boundary_iff (P : FiniteCyclicPresentation) (a : P.Edge)
    (p : P1.ExpandedSourcePosition P a) :
    (P1.expand P a).IsBoundaryEdge (P1.expandedOccurrenceAt P a p).edge ↔
      P.IsBoundaryEdge p.1.edge := by
  rw [BoundaryOccurrence.edge, P1.expandedOccurrenceAt_dart]
  exact P1.isBoundaryEdge_expandedSubedge_iff P a p.1.dart p.2

/-- The exact existing weighted-disk P1 homeomorphism preserves all free subarcs. -/
theorem p1_preserves (P : FiniteCyclicPresentation) (a : P.Edge) (vp : P.IsSurfaceValid) :
    Preserves (P1.realizationHomeomorph P a vp) := by
  let vq := P1.expand_isSurfaceValid P a vp
  let h := P1.realizationHomeomorph P a vp
  intro x
  constructor
  · rintro ⟨o, hb, t, rfl⟩
    by_cases hs : o.edge = a
    · rcases le_total (t : ℝ) (1 / 2) with ht | ht
      · let p : P1.ExpandedSourcePosition P a := ⟨o, P1.zeroOffset a o.dart⟩
        refine ⟨P1.expandedOccurrenceAt P a p, (expanded_boundary_iff P a p).mpr hb,
          P1.firstHalfParameter t ht, ?_⟩
        change (P1.expand P a).polygonalMk vq
          (P1.preHomeomorph P a vp ((P.occurrenceSide o).point t)) = _
        rw [P1.preHomeomorph_occurrenceSide_firstHalf P a vp o hs t ht]
      · let p : P1.ExpandedSourcePosition P a := ⟨o, P1.oneOffset a o.dart hs⟩
        refine ⟨P1.expandedOccurrenceAt P a p, (expanded_boundary_iff P a p).mpr hb,
          P1.secondHalfParameter t ht, ?_⟩
        change (P1.expand P a).polygonalMk vq
          (P1.preHomeomorph P a vp ((P.occurrenceSide o).point t)) = _
        rw [P1.preHomeomorph_occurrenceSide_secondHalf P a vp o hs t ht]
    · let p : P1.ExpandedSourcePosition P a := ⟨o, P1.zeroOffset a o.dart⟩
      refine ⟨P1.expandedOccurrenceAt P a p, (expanded_boundary_iff P a p).mpr hb, t, ?_⟩
      change (P1.expand P a).polygonalMk vq
        (P1.preHomeomorph P a vp ((P.occurrenceSide o).point t)) = _
      rw [P1.preHomeomorph_occurrenceSide_of_not_selected P a vp o hs]
  · rintro ⟨o, hb, t, he⟩
    obtain ⟨p, hp⟩ := (P1.expandedOccurrenceEquiv P a).surjective o
    change P1.expandedOccurrenceAt P a p = o at hp
    subst o
    refine ⟨p.1, (expanded_boundary_iff P a p).mp hb,
      P1.unexpandParameter a p.1.dart p.2 t, ?_⟩
    calc
      x = h.symm (h x) := (h.symm_apply_apply x).symm
      _ = h.symm ((P1.expand P a).polygonalMk vq
          (((P1.expand P a).occurrenceSide (P1.expandedOccurrenceAt P a p)).point t)) :=
        congrArg h.symm he
      _ = P.polygonalMk vp ((P1.preHomeomorph P a vp).symm
          (((P1.expand P a).occurrenceSide (P1.expandedOccurrenceAt P a p)).point t)) := rfl
      _ = P.polygonalMk vp ((P.occurrenceSide p.1).point
          (P1.unexpandParameter a p.1.dart p.2 t)) := by
        rw [P1.preHomeomorph_symm_expandedOccurrenceAt P a vp p t]

theorem p1_pair (P : FiniteCyclicPresentation) (a : P.Edge) (vp : P.IsSurfaceValid) :
    PairEquivalent P (P1.expand P a) vp (P1.expand_isSurfaceValid P a vp) :=
  ⟨P1.realizationHomeomorph P a vp, p1_preserves P a vp⟩

end WP.Topology.FiniteCyclicBoundaryPair

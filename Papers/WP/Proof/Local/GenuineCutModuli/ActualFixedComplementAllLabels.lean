import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderClassical
import Papers.WP.Proof.Critical.OriginalIntersections.CutGeometry
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPlacedWordTransport

/-! A single placement simultaneously reads the old cuff, cusp and interior primitive labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

open WP.V5.Stage1.OriginalIntersections
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B0 : SourceBundle A AC.complete_domain}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)

set_option maxHeartbeats 1600000 in
-- All statements use the same positive slice, representation, coordinate and ambient placement.
theorem reads_fixed_complement_all_labels_iff (s : PositiveOldLengths k)
    (Y : G.Moduli g (n - k) (markedComplementLengths hn s)) (p : FixedBorderPantsPoint o) :
    ReadsFixedWPComplement AC Cuts W0 D o hg hn s Y p ↔
  let hs : Stable g (n - k) := by unfold Stable; omega
  let S := W0.typeData g (n - k) hs
  let L := markedComplementLengths hn s
  let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
  let E := Cuts.cut o.val p.1 p.2.val p.2.property
  let C := E.piece c
  let hr : k ≤ n - k := by omega
  ∃ (ρ : WP.V5.Local.BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (coord : CoreCoordinateRealization C.model.surface (WP.V5.Local.BorderedWP.markedImage ρ))
    (q : PSL2),
    (D.typeSource g (n - k) hs).toOriginal L
      (activeBoundaryLengths_nonneg hr s.val (fun i => (s.property i).le))
      (WP.V5.Local.BorderedWP.toModuli ρ) = Y ∧
    (∀ i : Fin k, ∃ j : Fin C.model.boundaries,
      (E.halfSideEquiv c j).val.1 = i ∧
      SameBoundaryDeckClass C.model.surface
        ((C.model.curves.representative (C.boundary.curve j)).deck : DeckIsometry)
        (coord.coordinate * ρ.val.hom (S.referencePeripheral.generator (Fin.castLE hr i))
          * coord.coordinate⁻¹)) ∧
    (∀ (x : ℍ) (hx : x ∈ CoreCover.coreDomain (WP.V5.Local.BorderedWP.markedImage ρ).val.group),
      C.point (coord.point ⟨projection (WP.V5.Local.BorderedWP.markedImage ρ) x, ⟨x, hx, rfl⟩⟩) =
        (A.model g n p.1).surface.project (q • x)) ∧
    (∀ i : Fin k, SameBoundaryDeckClass (A.model g n p.1).surface
      ((A.model g n p.1).curves.representative (A.primitiveEquiv g n p.1 (p.2.val i))).deck.val
      (q * ρ.val.hom (S.referencePeripheral.generator (Fin.castLE hr i)) * q⁻¹)) ∧
    (∀ γ : C.model.curves.Primitive, SameBoundaryDeckClass (A.model g n p.1).surface
      ((A.model g n p.1).curves.representative (C.primitiveProjection γ)).deck.val
      (q * ρ.val.hom (primitiveReferenceWord ρ coord γ) * q⁻¹)) ∧
    ∀ (i : Fin (n - k)) (j : {j : Fin n // (T.cut o.val).cuspVertex j = c}),
      (Fintype.equivFin ((T.cut o.val).Boundary c)).symm
          (pantsStarActualComplementLabels T o hn i) =
        Sum.inl j →
      let parent := W0.typeData g n (by unfold Stable; omega)
      SameBoundaryDeckClass (A.model g n p.1).surface
        (pslToIsometryHom ((parent.sourceCusps p.1).peripheral.generator j.val : PSL2))
        (q * ρ.val.hom (S.referencePeripheral.generator i) * q⁻¹) := by
  let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
  let E := Cuts.cut o.val p.1 p.2.val p.2.property
  let C := E.piece c
  constructor
  · rintro ⟨ρ, coord, q, hY, hold, hp, hcusp⟩
    let a := q * coord.coordinate⁻¹
    have hi : (interior C.model.surface.domain).Nonempty := by
      obtain ⟨_,x,hx,_⟩ := cut_piece_intrinsicInterior_nonempty E c
      exact ⟨x,hx⟩
    have hplace : ∀ z ∈ C.model.surface.domain,
        C.point (C.model.surface.project z) = (A.model g n p.1).surface.project (a • z) := by
      intro z hz
      rw [coord.domain_eq] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      rw [← coord.point_projection x hx]
      simpa only [a,mul_smul,inv_smul_smul] using hp x hx
    have hread (γ : C.model.curves.Primitive) (b : PSL2)
        (hb : SameBoundaryDeckClass C.model.surface (C.model.curves.representative γ).deck.val
          (coord.coordinate * b * coord.coordinate⁻¹)) :
        SameBoundaryDeckClass (A.model g n p.1).surface
          ((A.model g n p.1).curves.representative (C.primitiveProjection γ)).deck.val
          (q * b * q⁻¹) := by
      have h := placed_primitive_deck_class (AC.complete_domain g n p.1) C a hi hplace γ _ hb
      rwa [show a * (coord.coordinate * b * coord.coordinate⁻¹) * a⁻¹ = q * b * q⁻¹ by
        unfold a; group] at h
    refine ⟨ρ,coord,q,hY,hold,hp,?_,?_,hcusp⟩
    · intro i
      obtain ⟨j,hj,hb⟩ := hold i
      have h := hread (C.boundary.curve j) _ hb
      have he : C.primitiveProjection (C.boundary.curve j) =
          A.primitiveEquiv g n p.1 (p.2.val i) := by rw [E.boundary_eq,hj]
      rwa [he] at h
    · intro γ
      apply hread
      refine ⟨1,Or.inl ?_⟩
      simpa only [Subgroup.coe_one,inv_one,mul_one,one_mul] using
        reference_word_deck_representative ρ coord γ
  · rintro ⟨ρ,coord,q,hY,hold,hp,_,_,hcusp⟩
    exact ⟨ρ,coord,q,hY,hold,hp,hcusp⟩

end WP.V5.Stage1.LiteralCutTransplant

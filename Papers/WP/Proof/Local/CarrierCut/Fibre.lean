import Papers.WP.Proof.Local.CarrierCut.Nonzero
import Papers.WP.Proof.Local.IntrinsicLift.Fibre

/-! Actual selected-cut fibre transport AFTER produced geometric coverage.
The component-image equation is obtained from the complete boundary cut; it
is not supplied as a new normal source field or final hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators UpperHalfPlane
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.JointSupport
open WP.V5.Local.WordLines WP.V5.Local.BorderedSource WP.V5.ActualSignedFibre
open WP.V5.Local.CarrierIntegrability WP.V5.Local.SupportConjugation WP.V5.Local.FixedTuple
open WP.V5.IntrinsicLift

/-- Normal source/core data for a genuine carrier now transport to the
actual selected component of its PRODUCED boundary cut. The same-image
condition is derived by the geometric coverage proof, while native-cover
absolute integrability is preserved as a genuine equivalence. -/
theorem exists_selected_source_fibre_record
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (Q : IntrinsicPiece (A.model g n X))
    (QD : IntrinsicRegionData (A.model g n X) Q)
    (BD : IntrinsicBoundaryData (A.model g n X) Q)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty)
    (hQ : DeckRegularity Q.model.surface)
    (hCoreQ : Q.model.surface.domain=CoreCover.coreDomain (sourceDeck Q.model.surface))
    (aQ : PSL2) (hpQ : ∀v∈Q.model.surface.domain,
      Q.point (Q.model.surface.project v)=(A.model g n X).surface.project (aQ • v)) :
    ∃ κ : Fin (boundaryCatalogue (A.model g n X) Q).card→H.Primitive g n X,
      ∃ o : T.Orbit g n (boundaryCatalogue (A.model g n X) Q).card,
        ∃ ho : T.orbitMem o X κ,
        (∑e,H.length (κ e))≤boundaryLength Q.boundary ∧
        (∀i:Fin Q.model.boundaries,∃!e,
          A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
        (∀e,∃i:Fin Q.model.boundaries,
          A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
        ∀ C : CutComponentRealization A T o X κ ho,
          ∀ _CD : ∀c,IntrinsicRegionData (A.model g n X) (C.piece c),
          ∃!c : Fin (T.cut o).components,
            (Q.point '' intrinsicInterior Q.model=(C.piece c).point '' intrinsicInterior (C.piece c).model) ∧
            (C.piece c).model.negativeEuler=Q.model.negativeEuler ∧
            (∀ e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c) ∧
            ∀ (aC : PSL2)
              (_hpC : ∀v∈(C.piece c).model.surface.domain,
                (C.piece c).point ((C.piece c).model.surface.project v)=
                  (A.model g n X).surface.project (aC • v))
              (Gamma : CoreGroup) (_coreC : CoreCoordinateRealization (C.piece c).model.surface Gamma.val)
              (R0 : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ),
              ((∫ fr,signedQuotientTupleSum (sourceGroup Q.model.surface hQ) R0 j
                (relativeCoreSubset Q.model.surface (sourceGroup Q.model.surface hQ) j)
                (relativeCoreSubset_invariant Q.model.surface hQ hCoreQ
                  (sourceGroup Q.model.surface hQ) rfl j) f fr
                  ∂frameMeasure (sourceGroup Q.model.surface hQ))=signedFibre Gamma R0 j f) ∧
              (Integrable (signedQuotientTupleSum (sourceGroup Q.model.surface hQ) R0 j
                (relativeCoreSubset Q.model.surface (sourceGroup Q.model.surface hQ) j)
                (relativeCoreSubset_invariant Q.model.surface hQ hCoreQ
                  (sourceGroup Q.model.surface hQ) rfl j) f)
                  (frameMeasure (sourceGroup Q.model.surface hQ)) ↔
                Integrable (signedFrameValue Gamma R0 j f) (frameMeasure Gamma.val)) := by
  obtain ⟨κ,o,ho,hlen,hslots,hedges,hC⟩:=exists_complete_boundary_record A T AC X Q QD BD hne
  refine ⟨κ,o,ho,hlen,hslots,hedges,?_⟩
  intro C CD
  obtain ⟨c,hc,hunique⟩:=hC C CD
  have hi : (interior Q.model.surface.domain).Nonempty := by
    obtain ⟨p,hp⟩:=hne
    obtain ⟨q,hq,_⟩:=hp
    obtain ⟨v,hv,_⟩:=hq
    exact ⟨v,hv⟩
  refine ⟨c,⟨hc.1,hc.2.1,hc.2.2,?_⟩,?_⟩
  · intro aC hpC Gamma coreC R0 j f
    exact ⟨source_represented_signed_fibre (A.model g n X) (AC.complete_domain g n X)
      Q (C.piece c) aQ aC hi hpQ hpC hc.1 hQ hCoreQ Gamma coreC R0 j f,
      source_represented_integrable_iff (A.model g n X) (AC.complete_domain g n X)
        Q (C.piece c) aQ aC hi hpQ hpC hc.1 hQ hCoreQ Gamma coreC R0 j f⟩
  · intro d hd
    exact hunique d ⟨hd.1,hd.2.1,hd.2.2.1⟩

end WP.V5.CarrierCut

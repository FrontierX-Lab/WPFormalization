import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.FiniteCutConjugacy
import Papers.WP.Proof.Spectral.CriticalMatching.ModelCoreBudget.CompleteCoreImage
import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.DeckBands

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Stage1.FiniteCutPantsModel
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.ModelCoreBudget
open scoped UpperHalfPlane MatrixGroups

/-- A generic ACTUAL pants cut constructs the complete model isometry,
full actual area transport, SAME core image, and one actual signed SL frame.
There is no supportcluster or desired model identity field in the input. -/
theorem finite_cut_pants_complete_marking_for_lift (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z∈FiniteCut.cutOpen Delta F)
    (hgroup : FiniteCut.pieceGroup Delta F z=l.group)
    (hdomain : FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    (Q : PeripheralSystem Gamma 2) (bd : BoundarySystem Gamma 1)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    (hg : OriginalBD.geometricGenus Delta F z hz hf hs hd=0)
    (lModel : SL2Lift (Deck (sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)))) :
    let Model := sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)
    let _ := lift_discrete (Deck Model) lModel
    let _ := native_free_of_torsionFree (Deck Model) Model.property.2
    let _ := lift_free (Deck Model) lModel
    ∃ Φ : SLQuotient Model lModel ≃ₜ OrbitSurface (FiniteCut.pieceGroup Delta F z),
      Isometry Φ ∧ MeasurePreserving Φ (OrbitSurface.area lModel.group)
        (OrbitSurface.area (FiniteCut.pieceGroup Delta F z)) ∧
      Φ '' (OrbitSurface.projection lModel.group '' CoreCover.coreDomain Model.val.group)=
        OrbitSurface.projection (FiniteCut.pieceGroup Delta F z) '' FiniteCut.pieceDomain Delta F z ∧
      ∃ (ED : lModel.group ≃* FiniteCut.pieceGroup Delta F z) (A : SL(2,ℝ)),
        (∀ γ : lModel.group,(ED γ : SL(2,ℝ))=A*γ*A⁻¹ ∨ (ED γ : SL(2,ℝ))= -(A*γ*A⁻¹)) ∧
        ∀ w : ℍ,Φ (OrbitSurface.projection lModel.group w)=
          OrbitSurface.projection (FiniteCut.pieceGroup Delta F z) (A • w) := by
  dsimp only
  let Model := sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)
  let _ := lift_discrete (Deck Model) lModel
  let _ := native_free_of_torsionFree (Deck Model) Model.property.2
  let _ := lift_free (Deck Model) lModel
  let _ := lift_discrete (Deck Gamma) l
  let _ := native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let _ := lift_free (Deck Gamma) l
  obtain ⟨C,hC⟩ := finite_cut_pants_conjugacy Gamma l Delta hf F hs hd z hz hgroup hdomain Q bd R P pants hg
  let hInv := conjugate_map_inverse Gamma Model C hC
  have hAux (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
      (hEq : l.group=G) :
      ∃ Φ : SLQuotient Model lModel ≃ₜ OrbitSurface G,
        Isometry Φ ∧ MeasurePreserving Φ (OrbitSurface.area lModel.group) (OrbitSurface.area G) ∧
        Φ '' (OrbitSurface.projection lModel.group '' CoreCover.coreDomain Model.val.group)=
          OrbitSurface.projection G '' FiniteCut.pieceDomain Delta F z ∧
        ∃ (ED : lModel.group ≃* G) (A : SL(2,ℝ)),
          (∀ γ : lModel.group,(ED γ : SL(2,ℝ))=A*γ*A⁻¹ ∨ (ED γ : SL(2,ℝ))= -(A*γ*A⁻¹)) ∧
          ∀ w : ℍ,Φ (OrbitSurface.projection lModel.group w)=OrbitSurface.projection G (A • w) := by
    subst G
    let Φ := completeLiftedConjugacy Model Gamma lModel l C⁻¹ hInv
    obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective C⁻¹
    refine ⟨Φ,completeLiftedConjugacy_isometry Model Gamma lModel l C⁻¹ hInv,
      completeLiftedConjugacy_measurePreserving Model Gamma lModel l C⁻¹ hInv,?_,
      completeLiftedDeckEquiv Model Gamma lModel l C⁻¹ hInv,A,
      completeLiftedDeckEquiv_sign Model Gamma lModel l C⁻¹ hInv A hA,?_⟩
    · exact (completeLiftedConjugacy_core_image Model Gamma lModel l C⁻¹ hInv).trans
        (congrArg (fun K : Set ℍ=>OrbitSurface.projection l.group '' K) hdomain.symm)
    · intro w
      rw [completeLiftedConjugacy_projection,←hA]
      rfl
  exact hAux _ hgroup.symm

theorem finite_cut_pants_complete_marking (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : ℍ) (hz : z∈FiniteCut.cutOpen Delta F)
    (hgroup : FiniteCut.pieceGroup Delta F z=l.group)
    (hdomain : FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)
    (Q : PeripheralSystem Gamma 2) (bd : BoundarySystem Gamma 1)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    (hg : OriginalBD.geometricGenus Delta F z hz hf hs hd=0) :
    let Model := sourceParabolicAtWaist (bd.lengths 0) (bd.lengths_pos 0)
    let lModel := sourceCoherentLiftAtWaist (bd.lengths 0) (bd.lengths_pos 0)
    let _ := lift_discrete (Deck Model) lModel
    let _ := native_free_of_torsionFree (Deck Model) Model.property.2
    let _ := lift_free (Deck Model) lModel
    ∃ Φ : SLQuotient Model lModel ≃ₜ OrbitSurface (FiniteCut.pieceGroup Delta F z),
      Isometry Φ ∧ MeasurePreserving Φ (OrbitSurface.area lModel.group)
        (OrbitSurface.area (FiniteCut.pieceGroup Delta F z)) ∧
      Φ '' (OrbitSurface.projection lModel.group '' CoreCover.coreDomain Model.val.group)=
        OrbitSurface.projection (FiniteCut.pieceGroup Delta F z) '' FiniteCut.pieceDomain Delta F z ∧
      ∃ (ED : lModel.group ≃* FiniteCut.pieceGroup Delta F z) (A : SL(2,ℝ)),
        (∀ γ : lModel.group,(ED γ : SL(2,ℝ))=A*γ*A⁻¹ ∨ (ED γ : SL(2,ℝ))= -(A*γ*A⁻¹)) ∧
        ∀ w : ℍ,Φ (OrbitSurface.projection lModel.group w)=
          OrbitSurface.projection (FiniteCut.pieceGroup Delta F z) (A • w) :=
  finite_cut_pants_complete_marking_for_lift Gamma l Delta hf F hs hd z hz hgroup hdomain Q bd R P pants hg
    (sourceCoherentLiftAtWaist (bd.lengths 0) (bd.lengths_pos 0))

end WP.V5.Stage1.FiniteCutPantsModel

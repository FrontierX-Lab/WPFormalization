import Papers.WP.Proof.Local.CoreSL.TraceCut
import Papers.WP.Proof.Local.FullWordCut.Ellipticity

noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.BasedCarrier WP.V5.Local.SupportCut
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking

/-- The original finite class family, with each original physical PSL axis. -/
def sourceCutAxes (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
    (h : DeckRegularity S) (F : Finset C.Primitive) : Fin F.card → PSLAxis (sourceGroup S h) :=
  fun i => sourceCurveAxis S C h (F.equivFin.symm i).val

lemma sourceCut_union (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S) (F : Finset C.Primitive) :
    downstairsCut (sourceGroup S h) (sourceCutAxes S C h F) =
      sourceRead S hc h '' (⋃ c ∈ F, C.trace c) := by
  change (⋃ i, pslAxisTrace (sourceGroup S h) (sourceCurveAxis S C h (F.equivFin.symm i).val)) = _
  simp_rw [←sourceRead_trace S hc h C]
  rw [←Set.image_iUnion]
  apply congrArg (fun A : Set S.Point => sourceRead S hc h '' A)
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion₂.mpr ⟨_,(F.equivFin.symm i).property,hi⟩
  · intro hp
    obtain ⟨c,hcF,hp⟩ := mem_iUnion₂.mp hp
    refine mem_iUnion.mpr ⟨F.equivFin ⟨c,hcF⟩,?_⟩
    simpa only [Equiv.symm_apply_apply] using hp

lemma sourceCutOpen_eq (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S) (F : Finset C.Primitive) :
    cutOpen (sourceGroup S h) (sourceCutAxes S C h F) =
      (S.project ⁻¹' (⋃ c ∈ F, C.trace c))ᶜ := by
  unfold cutOpen
  rw [sourceCut_union S hc C h F]
  congr 1
  ext z
  change projection (sourceGroup S h) z ∈ sourceRead S hc h '' (⋃ c ∈ F, C.trace c) ↔
    S.project z ∈ (⋃ c ∈ F, C.trace c)
  rw [←sourceRead_project S hc h z]
  constructor
  · rintro ⟨q,hq,he⟩
    exact (sourceRead S hc h).injective he ▸ hq
  · intro hz
    exact ⟨_,hz,rfl⟩

/-- The PSL and coherent-SL complements coincide literally on H2. -/
lemma sl_psl_cutOpen_eq (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S)
    (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    WP.Geometry.HyperbolicModel.FiniteCut.cutOpen l.group (cutClasses S hc C l F) =
      cutOpen (sourceGroup S h) (sourceCutAxes S C h F) := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  rw [cutOpen_eq S hc C l F,sourceCutOpen_eq S hc C h F]

end WP.V5.Local.CoreSL

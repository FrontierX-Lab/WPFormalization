import Papers.WP.Proof.Local.CarrierPartition.Event

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierPartition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation WP.V5.Local.WordClusters
open WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.CyclicCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

lemma sourceCurveAxis_deck_injective (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (h : DeckRegularity S) (C : PrimitiveGeometry.{u,v} S) {gamma delta : C.Primitive}
    (he : (sourceCurveAxis S C h gamma).deck=(sourceCurveAxis S C h delta).deck) : gamma=delta := by
  have hc' : C.classOf (axisToSource S hc h (sourceCurveAxis S C h gamma))=
      C.classOf (axisToSource S hc h (sourceCurveAxis S C h delta)) := by
    apply (C.class_eq_iff _ _).mpr
    apply (conjugacy_transport S h _ _).mp
    refine ⟨1,Or.inl ?_⟩
    simpa only [one_mul,mul_one,inv_one] using he.symm
  simpa only [sourceCurveAxis_class] using hc'

/-- EVERY original finite primitive catalogue is literally the closed-word
catalogue of an actual finite based word family. The roots are the original
primitive source axes with multiplicity one, not an arbitrary geometric
realization or a desired support/MI identity. -/
theorem exists_word_catalog_presentation (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (h : DeckRegularity S) (C : PrimitiveGeometry.{u,v} S) (F : Finset C.Primitive) :
    ∃ (W : Finset PSL2) (E : WordRootFamily (sourceGroup S h) W),
      closedWordCatalog S hc h C W E=F := by
  let W := F.image (fun gamma => ((sourceCurveAxis S C h gamma).deck : PSL2))
  have hpre (w : axialWords W) : ∃ gamma ∈ F, ((sourceCurveAxis S C h gamma).deck : PSL2)=w.val := by
    exact Finset.mem_image.mp (Finset.mem_filter.mp w.property).1
  let E : WordRootFamily (sourceGroup S h) W := fun w => {
    root := sourceCurveAxis S C h ((hpre w).choose)
    multiplicity := 1
    multiplicity_pos := by norm_num
    power_eq := by simpa only [pow_one] using (hpre w).choose_spec.2 }
  have hE (w : axialWords W) : closedWordClass S hc h C W E w=(hpre w).choose := by
    change C.classOf (axisToSource S hc h (sourceCurveAxis S C h ((hpre w).choose)))=_
    exact sourceCurveAxis_class S hc h C _
  refine ⟨W,E,?_⟩
  ext gamma
  constructor
  · intro hg
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hg
    rw [hE] at hw
    exact hw ▸ (hpre w).choose_spec.1
  · intro hg
    let a := sourceCurveAxis S C h gamma
    let w : axialWords W := ⟨(a.deck : PSL2),Finset.mem_filter.mpr ⟨
      Finset.mem_image.mpr ⟨gamma,hg,rfl⟩,⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩⟩⟩
    have hdeck : (sourceCurveAxis S C h ((hpre w).choose)).deck=a.deck :=
      Subtype.ext (hpre w).choose_spec.2
    have he := sourceCurveAxis_deck_injective S hc h C hdeck
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,(hE w).trans he⟩

/-- An arbitrary ACTUAL physical carrier image has a word-cluster
presentation suitable for the proved fixed-support orbital theorem. No
presentation is inserted in a definition by an admitted selector. -/
theorem carrierImage_has_word_presentation (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (Y : CarrierImage B hc SP) :
    ∃ (W : Finset PSL2) (E : WordRootFamily (sourceGroup B.surface h) W)
      (s : SupportCluster B hc h W E), Y.val=filledInterior B hc h W E SP s := by
  obtain ⟨F,hF⟩ := Y.property
  obtain ⟨W,E,hE⟩ := exists_word_catalog_presentation B.surface hc h B.curves F
  change closedWordCatalog B.surface hc h B.curves W E=F at hE
  rw [←hE] at hF
  change Y.val ∈ filledImages B hc SP (catalog B hc h W E) at hF
  rw [filledImages_word_catalog] at hF
  obtain ⟨s,hs⟩ := hF
  exact ⟨W,E,s,hs⟩

end WP.V5.Local.CarrierPartition

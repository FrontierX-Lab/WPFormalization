import Papers.WP.Proof.RandomGeometry.V5BCNative.RootSourceAttachment.BindProduct
import Papers.WP.Proof.RandomGeometry.V5BCNative.QInfiniteRealization.LawSupport

/-! Literal root-complete-decoration times full Source, attached without
resampling any mark, other finite child, side tree or direction. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootSourceAttachment
open MeasureTheory Common VertexRoot StarFactor RootPrefixGeometry CyclicReroot
open scoped ENNReal

lemma actual_completeAtPort_source (S : ClassicalSpineSource halfType)
    (d : RootDecoration) (I : BlackPort d.1) :
    ((completeAtPort d I).prod S.probability).map (fun q => attachSource q.1 q.2)=
      infiniteStarAtPort S d I := by
  let : IsProbabilityMeasure (S.probability : Measure (Spine halfType.val)) := S.isProbability
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  let : IsProbabilityMeasure ordinaryChildLaw :=
    (finite_and_critical_probability (Real.pi/2) (by constructor <;> linarith [Real.pi_pos]) 1 (by omega)).2.2
  let f : OtherChildren d.1 I → CompleteDecoration := fun t => ⟨d.1,(d.2,⟨I,t⟩)⟩
  have hf : Measurable f := (WP.V5.BC.measurable_sigma_inclusion d.1).comp
    (measurable_const.prodMk (WP.V5.BC.measurable_sigma_inclusion I))
  change (((Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw)).map f).prod S.probability).map _=_
  erw [←Measure.map_id (μ := (S.probability : Measure (Spine (Real.pi/2)))),
    Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_map measurable_attachSource (hf.prodMap measurable_id)]
  rfl

lemma actual_attachComplete_source (S : ClassicalSpineSource halfType) (d : RootDecoration) :
    ((attachCompleteDecoration d).prod S.probability).map (fun q => attachSource q.1 q.2)=
      attachInfiniteStar S d := by
  let : IsProbabilityMeasure (S.probability : Measure (Spine halfType.val)) := S.isProbability
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  erw [attachCompleteDecoration_sum,Measure.prod_smul_left,Measure.map_smul,
    Measure.prod_sum_left,Measure.map_sum measurable_attachSource.aemeasurable,
    attachInfiniteStar_sum]
  congr 1
  · exact congrArg Measure.sum (funext (actual_completeAtPort_source S d))
  · exact measurable_attachSource.aemeasurable

/-- Exact actual q-star law, with the original bounded-area-biased root,
uniform port, every other critical child and the same full Source. -/
theorem actual_complete_source_attachment_law (S : ClassicalSpineSource halfType) :
    (infiniteCompleteDecorationLaw.prod S.probability).map (fun q => attachSource q.1 q.2)=
      infiniteStarLaw S := by
  let : IsProbabilityMeasure (S.probability : Measure (Spine halfType.val)) := S.isProbability
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  have hp := prod_bind_eq sizeBiasedRootQ attachCompleteDecoration
    (S.probability : Measure (Spine (Real.pi/2))) measurable_attachCompleteDecoration
  have hm := measurable_prod_measure attachCompleteDecoration
    (S.probability : Measure (Spine (Real.pi/2))) measurable_attachCompleteDecoration
  erw [infiniteCompleteDecorationLaw,hp,
    map_bind_eq sizeBiasedRootQ (fun d => (attachCompleteDecoration d).prod
      (S.probability : Measure (Spine (Real.pi/2)))) _ hm measurable_attachSource]
  change sizeBiasedRootQ.bind _=sizeBiasedRootQ.bind (attachInfiniteStar S)
  exact congrArg (Measure.bind sizeBiasedRootQ) (funext (actual_attachComplete_source S))

end WP.V5.Brownian.BC.RootSourceAttachment

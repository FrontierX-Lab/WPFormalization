import Papers.WP.Proof.Local.CarrierPartition.Whole
import Papers.WP.Proof.Local.CyclicSupport.Classification
import Papers.WP.Proof.Local.CuspLabels.Axial

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CyclicSupport WP.V5.Local.WordClusters
open WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent WP.V5.Local.FixedTuple
open WP.V5.Local.CarrierPartition WP.V5.Local.SupportEvent
open WP.V5.Local.PhysicalCosets WP.V5.Local.SupportCosets WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)

def ParabolicSupport (H : Subgroup PSL2) : Prop :=
  ∃ p : PSL2, IsPrimitiveIn (sourceGroup B.surface h).val.group p ∧ H=Subgroup.zpowers p ∧
    ∃ A : SL(2,ℝ), (QuotientGroup.mk A : PSL2)=p ∧ |Matrix.trace A.val|=2

def SimpleCyclicSupport (H : Subgroup PSL2) : Prop :=
  ∃ r : PSLAxis (sourceGroup B.surface h), H=Subgroup.zpowers (r.deck : PSL2) ∧
    SimpleTrace B (B.curves.classOf (axisToSource B.surface hc h r))

lemma primitive_axis_psl (r : PSLAxis (sourceGroup B.surface h)) :
    IsPrimitiveIn (sourceGroup B.surface h).val.group (r.deck : PSL2) :=
  (RootClosed.native_primitive_iff_psl _ _).mp (RootClosed.axis_native_primitive _ r)

lemma trace_two_not_axial {p : PSL2} (A : SL(2,ℝ))
    (hA : (QuotientGroup.mk A : PSL2)=p) (ht : |Matrix.trace A.val|=2) : ¬IsAxial p := by
  intro hx
  rw [←hA] at hx
  have hh := (isAxial_mk_iff A).mp hx
  rw [ht] at hh
  exact (lt_irrefl 2) hh

lemma parabolic_simple_disjoint (H : Subgroup PSL2) :
    ¬(ParabolicSupport B h H ∧ SimpleCyclicSupport B hc h H) := by
  rintro ⟨⟨p,hp,hH,A,hA,ht⟩,r,hr,hs⟩
  have hm : p ∈ Subgroup.zpowers (r.deck : PSL2) := by
    rw [←hr,hH]
    exact Subgroup.mem_zpowers _
  have he := WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ r.deck.property hp hm
  apply trace_two_not_axial A hA ht
  rcases he with he | he
  · rw [he]
    exact CuspLabels.axis_isAxial r
  · rw [he]
    exact CuspLabels.isAxial_inv (CuspLabels.axis_isAxial r)

lemma cyclic_word_class_eq_axis (W : Finset PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) W)
    (r : PSLAxis (sourceGroup B.surface h))
    (hW : ∀ w∈W, w ∈ Subgroup.zpowers (r.deck : PSL2)) (w0 : axialWords W) :
    closedWordClass B.surface hc h B.curves W D w0 =
      B.curves.classOf (axisToSource B.surface hc h r) := by
  have hr := cyclic_word_root_eq_or_inverse B h W D (r.deck : PSL2)
    (primitive_axis_psl B h r) hW w0
  apply (B.curves.class_eq_iff _ _).mpr
  apply (conjugacy_transport B.surface h _ _).mp
  refine ⟨1,?_⟩
  simp only [one_mul,inv_one,mul_one]
  rcases hr with hr | hr
  · exact Or.inl (Subtype.ext hr.symm)
  · right
    apply Subtype.ext
    change (r.deck : PSL2)=((D w0).root.deck : PSL2)⁻¹
    rw [hr,inv_inv]

lemma parabolic_no_support {j : ℕ} (a : Fin j → PSL2)
    (he : ParabolicSupport B h (tupleGeneratedGroup a))
    (SP : SupportingPieceClassics B hc) (Y : Set B.surface.Point) :
    ¬physicalWordSupport B hc h SP Y a := by
  rintro ⟨D,hD⟩
  rw [filledImages_word_catalog] at hD
  obtain ⟨s,_hs⟩ := hD
  obtain ⟨w0,hw0⟩ := support_cluster_has_interior_word B hc h (shortBasedWords a) D SP s
  obtain ⟨p,hp,hH,A,hA,ht⟩ := he
  have hW (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Subgroup.zpowers p :=
    hH ▸ CarrierWords.shortBasedWords_mem_generated a w hw
  have hr := cyclic_word_root_eq_or_inverse B h (shortBasedWords a) D p hp hW w0
  have hax := CuspLabels.axis_isAxial (D w0).root
  apply trace_two_not_axial A hA ht
  rcases hr with hr | hr
  · rwa [hr] at hax
  · have hh := CuspLabels.isAxial_inv hax
    simpa only [hr,inv_inv] using hh

lemma simple_cyclic_no_support {j : ℕ} (a : Fin j → PSL2)
    (he : SimpleCyclicSupport B hc h (tupleGeneratedGroup a))
    (SP : SupportingPieceClassics B hc) (Y : Set B.surface.Point) :
    ¬physicalWordSupport B hc h SP Y a := by
  rintro ⟨D,hD⟩
  rw [filledImages_word_catalog] at hD
  obtain ⟨s,_hs⟩ := hD
  obtain ⟨w0,hw0⟩ := support_cluster_has_interior_word B hc h (shortBasedWords a) D SP s
  obtain ⟨r,hH,hs⟩ := he
  have hW (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Subgroup.zpowers (r.deck : PSL2) :=
    hH ▸ CarrierWords.shortBasedWords_mem_generated a w hw
  have hSingle := cyclic_cluster_singleton B hc h (shortBasedWords a) D (r.deck : PSL2)
    (primitive_axis_psl B h r) hW w0 s.val
  apply cluster_dichotomy_disjoint B hc h (shortBasedWords a) D s.val
  refine ⟨s.property,_,hSingle,?_⟩
  rw [cyclic_word_class_eq_axis B hc h (shortBasedWords a) D r hW w0]
  exact hs

/-- Positive-order support trichotomy on the literal tuple, with no root
family or desired partition identity supplied as a premise. -/
theorem primitive_tuple_three_supports {j : ℕ} (hj : 0<j)
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) (SP : SupportingPieceClassics B hc) :
    ParabolicSupport B h (tupleGeneratedGroup (fun i => (a.val i : PSL2))) ∨
    SimpleCyclicSupport B hc h (tupleGeneratedGroup (fun i => (a.val i : PSL2))) ∨
    a ∈ nonannularPrimitiveTupleSubset B hc h SP j := by
  let b : Fin j → PSL2 := fun i => (a.val i : PSL2)
  obtain ⟨D⟩ := exists_wordRootFamily (sourceGroup B.surface h) (shortBasedWords b)
    (shortBasedWords_mem_group b _ (fun i => (a.property.2 i).1))
  have hinj : Function.Injective b := fun i k he => a.property.1 (Subtype.ext he)
  rcases primitive_tuple_qualitative_support B hc h SP b hj a.property.2 hinj D with ⟨he,_⟩ | hs
  · rcases he with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · obtain ⟨s,_⟩ := hs
    right;right
    refine ⟨filledInterior B hc h (shortBasedWords b) D SP s,D,?_⟩
    rw [filledImages_word_catalog]
    exact ⟨s,rfl⟩

end WP.V5.Stage1.PositiveTupleSplit

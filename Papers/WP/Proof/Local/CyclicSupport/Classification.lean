import Papers.WP.Proof.Local.CyclicSupport.Minimality
import Papers.WP.Proof.Local.ParabolicCut.NonellipticTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.CyclicSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.SupportCut WP.V5.Local.CutTree WP.V5.Local.FilledComponent WP.V5.Local.TupleAnnular
open WP.V5.Local.CarrierWords WP.V5.Local.CarrierMinimality
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)

def ElementarySupport (H : Subgroup PSL2) : Prop :=
  (∃ p : PSL2, IsPrimitiveIn (sourceGroup B.surface h).val.group p ∧ H = Subgroup.zpowers p ∧
    ∃ A : SL(2, ℝ), (QuotientGroup.mk A : PSL2) = p ∧ |Matrix.trace A.val| = 2) ∨
  (∃ r : PSLAxis (sourceGroup B.surface h), H = Subgroup.zpowers (r.deck : PSL2) ∧
    SimpleTrace B (B.curves.classOf (axisToSource B.surface hc h r)))

/-- An existence/minimality CONCLUSION on literal geometry, not an interface
field. All support labels and groups are the fixed actual graph/cut objects. -/
def HasMinimalBasedSupport (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (P : SupportingPieceClassics B hc) (H : Subgroup PSL2) : Prop :=
  ∃ (s : SupportCluster B hc h W D) (v : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P)),
    (∀ d : SupportCluster B hc h W D, d = s) ∧
    (H ≤ (componentStabilizer (sourceGroup B.surface h) (fullCutAxes B hc h W D P) v).map (sourceGroup B.surface h).val.group.subtype) ∧
    (componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) v ∩ liftedInterior B hc h W D P s).Nonempty ∧
    (fullCutClasses B hc h W D P = boundaryClasses (clusterSupport B hc h W D P s.val s.property).piece) ∧
    ∀ (Z : IntrinsicPiece B) (_RG : IntrinsicRegionData B Z) (_BD : IntrinsicBoundaryData B Z)
      (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h)),
      (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ∩ B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty →
      H ≤ (componentStabilizer (sourceGroup B.surface h) (boundaryAxes Z h) c).map (sourceGroup B.surface h).val.group.subtype →
      filledInterior B hc h W D P s ⊆ Z.point '' intrinsicInterior Z.model

variable (P : SupportingPieceClassics B hc)

theorem cyclic_nonsimple_full_support {j : ℕ} (a : Fin j → PSL2) (hj : 0 < j)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) (hcyc : IsCyclic (tupleGeneratedGroup a))
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) (w0 : axialWords (shortBasedWords a))
    (hNS : ¬SimpleTrace B (closedWordClass B.surface hc h B.curves (shortBasedWords a) D w0)) :
    HasMinimalBasedSupport B hc h (shortBasedWords a) D P (tupleGeneratedGroup a) := by
  obtain ⟨i,hi,hpair⟩ := cyclic_tuple_generated_by_entry _ a hj ha hcyc
  have hWords (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Subgroup.zpowers (a i) :=
    hi ▸ shortBasedWords_mem_generated a w hw
  obtain ⟨s,v,hCarry,hMeet,hCut⟩ := cyclic_tuple_nonsimple_actual_carrier B hc h P a hj ha hcyc D w0 hNS
  refine ⟨s,v,?_,hCarry,hMeet,hCut,?_⟩
  · intro d
    exact Subtype.ext ((cyclic_cluster_unique B hc h (shortBasedWords a) D (a i) (ha i) hWords w0 d.val).trans
      (cyclic_cluster_unique B hc h (shortBasedWords a) D (a i) (ha i) hWords w0 s.val).symm)
  · intro Z RG BD c hmeet hCarried
    exact support_minimal_of_based_tuple_carried B hc h a D P Z RG BD c hmeet hCarried s

theorem cyclic_primitive_tuple_support_cases {j : ℕ} (a : Fin j → PSL2) (hj : 0 < j)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) (hcyc : IsCyclic (tupleGeneratedGroup a))
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) :
    ElementarySupport B hc h (tupleGeneratedGroup a) ∨ HasMinimalBasedSupport B hc h (shortBasedWords a) D P (tupleGeneratedGroup a) := by
  obtain ⟨i,hi,hpair⟩ := cyclic_tuple_generated_by_entry _ a hj ha hcyc
  have hWords (w : PSL2) (hw : w ∈ shortBasedWords a) : w ∈ Subgroup.zpowers (a i) :=
    hi ▸ shortBasedWords_mem_generated a w hw
  by_cases hAx : Nonempty (axialWords (shortBasedWords a))
  · obtain ⟨w0⟩ := hAx
    by_cases hSimple : SimpleTrace B (closedWordClass B.surface hc h B.curves (shortBasedWords a) D w0)
    · left; right
      refine ⟨(D w0).root,?_,hSimple⟩
      rcases cyclic_word_root_eq_or_inverse B h (shortBasedWords a) D (a i) (ha i) hWords w0 with hr | hr
      · rwa [hr]
      · rwa [hr,Subgroup.zpowers_inv]
    · exact Or.inr (cyclic_nonsimple_full_support B hc h P a hj ha hcyc D w0 hSimple)
  · left; left
    have hNo : ¬IsAxial (a i) := by
      intro hax
      have hiW : a i ∈ shortBasedWords a := Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
      exact hAx ⟨⟨a i,Finset.mem_filter.mpr ⟨hiW,hax⟩⟩⟩
    obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a i)
    let _ : DiscreteTopology (Deck (sourceGroup B.surface h)) := (sourceGroup B.surface h).property.1
    have hge := ParabolicCut.abs_trace_ge_two (sourceGroup B.surface h).val.group
      (sourceGroup B.surface h).property.2 A (by rw [hA]; exact (ha i).1)
    have hnot : ¬2 < |Matrix.trace A.val| := by
      intro hlt
      apply hNo
      rw [← hA]
      exact (isAxial_mk_iff A).mpr hlt
    exact ⟨a i,ha i,hi,A,hA,le_antisymm (le_of_not_gt hnot) hge⟩

/-- Full qualitative actual based-support dichotomy. Quantitative area and
perimeter bounds and orbital integration are separate still-open targets. -/
theorem primitive_tuple_qualitative_support {j : ℕ} (a : Fin j → PSL2) (hj : 0 < j)
    (ha : ∀ i, IsPrimitiveIn (sourceGroup B.surface h).val.group (a i)) (hinj : Function.Injective a)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a)) :
    (ElementarySupport B hc h (tupleGeneratedGroup a) ∧ j ≤ 2) ∨
      HasMinimalBasedSupport B hc h (shortBasedWords a) D P (tupleGeneratedGroup a) := by
  by_cases hcyc : IsCyclic (tupleGeneratedGroup a)
  · rcases cyclic_primitive_tuple_support_cases B hc h P a hj ha hcyc D with he | hs
    · exact Or.inl ⟨he,cyclic_primitive_tuple_card_le_two _ a ha hinj hcyc⟩
    · exact Or.inr hs
  · right
    obtain ⟨s,hUnique,hCut,v,hCarry,hR⟩ := noncyclic_tuple_single_support_full_cut B hc h a (fun i => (ha i).1) D P hcyc
    obtain ⟨z,hz⟩ := componentRegion_nonempty _ _ v
    refine ⟨s,v,hUnique,hCarry,⟨z,hz,hR hz⟩,hCut,?_⟩
    intro Z RG BD c hmeet hCarried
    exact support_minimal_of_based_tuple_carried B hc h a D P Z RG BD c hmeet hCarried s

end WP.V5.Local.CyclicSupport

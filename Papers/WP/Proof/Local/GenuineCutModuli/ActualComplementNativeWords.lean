import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementInterior

/-! Every ordered reference word has exactly one realization on the marked complement. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements

theorem native_tuple_disjoint_of_simple_cut {Γ : SurfaceGroup} {r : ℕ}
    {B : BorderedGeometry.{u, v}} (C : CoreCoordinateRealization B.surface Γ)
    (b : Fin r → PSLAxis Γ) (hs : IsSimpleCut Γ b) :
    Pairwise (fun i j => Disjoint (B.curves.trace (B.curves.classOf (C.markedAxisEquiv (b i))))
      (B.curves.trace (B.curves.classOf (C.markedAxisEquiv (b j))))) := by
  intro i j hij
  rw [(C.marked_axis_class_length_trace B.curves (b i)).2,
    (C.marked_axis_class_length_trace B.curves (b j)).2]
  apply Set.disjoint_left.mpr
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨s, rfl⟩, he⟩
  have ht := congrArg Subtype.val (C.point.injective he)
  exact Set.disjoint_left.mp (hs.2 i j hij) ⟨(b i).axis t, mem_range_self t, rfl⟩
    ⟨(b j).axis s, mem_range_self s, ht⟩

set_option maxHeartbeats 4500000 in
-- The representative, core realization and marked primitive have dependent surface indices.
theorem actual_complement_native_ordered_word_unique
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {Source : SourceBundle A hc}
    {g n r : ℕ} {hStable : WP.Stable g n}
    (S : ClassicalWPTypeSource Source g n hStable)
    (L : Fin n → ℝ) (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (l₀ : SL2Lift (Deck S.reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M : GeometricMarkingGroup S.referencePeripheral)
    (Act : BorderedWP.InversePrecompositionAction S.referencePeripheral L M)
    (a : Fin r → PSLAxis S.reference.val) (ha : IsSimpleCut S.reference.val a)
    {B : BorderedGeometry.{u, v}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (w : MulAction.orbit (MappingClass S.referencePeripheral M)
      (fun i => referenceWordClass (a i).deck)) :
    ∃! γ : Fin r → B.curves.Primitive,
      (∀ i, referenceWordClass (primitiveReferenceWord ρ C (γ i)) = w.val i) ∧
      (∀ i, SimpleTrace B (γ i) ∧ B.curves.trace (γ i) ⊆ intrinsicInterior B ∧
        B.curves.length (γ i) = referenceWordLength ρ (w.val i)) ∧
      Pairwise (fun i j => Disjoint (B.curves.trace (γ i)) (B.curves.trace (γ j))) := by
  obtain ⟨k, hk⟩ := w.property
  let _ := M.inner_normal
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective k
  have hm : mappingClassOf S.referencePeripheral M d = k := hd
  obtain ⟨b, hs, hb, hInt⟩ := actual_positive_complement_tuple_interior S L ρ l₀ l M Act a ha d
  let γ i := B.curves.classOf (C.markedAxisEquiv (b i))
  have hw (i) : referenceWordClass (primitiveReferenceWord ρ C (γ i)) = w.val i := by
    rw [← hk, ← hm]
    change _ = referenceWordClass (d.val (a i).deck)
    symm
    apply (referenceWordClass_eq_iff _ _).mpr
    let g' := C.markedAxisEquiv.symm (B.curves.representative (γ i))
    have hEq : B.curves.classOf (C.markedAxisEquiv g') = γ i :=
      (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
        (B.curves.class_representative (γ i))
    have hRel : pslConjugateOrInverse (b i).deck g'.deck :=
      (C.marked_axis_class_eq_iff B.curves (b i) g').mp hEq.symm
    rw [hb] at hRel
    simpa only [MulEquiv.symm_apply_apply, primitiveReferenceWord] using
      pslConjugateOrInverse_map (markedReferenceDeckEquiv ρ).symm hRel
  refine ⟨γ, ⟨hw, ?_, native_tuple_disjoint_of_simple_cut C b hs⟩, ?_⟩
  · intro i
    have h := native_class_simple_interior_of_marked_axis C (b i) (hs.1 i) (hInt i)
    refine ⟨h.1, h.2, ?_⟩
    rw [← hw]
    exact (primitiveReferenceWord_length ρ C (γ i)).2
  · intro η hη
    funext i
    apply (primitiveReferenceWord_class_eq_iff ρ C (η i) (γ i)).mpr
    exact (referenceWordClass_eq_iff _ _).mp ((hη.1 i).trans (hw i).symm)

end WP.V5.Local.BorderedSource

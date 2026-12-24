import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedDescriptorLaw

/-! The same four count arguments for independent universe levels of curves and moduli.
The actual ambient cut model has its primitive curves in the third geometry universe. -/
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

universe u v w u' v'
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements

set_option maxHeartbeats 4500000 in
-- The representative, core realization and marked primitive have dependent surface indices.
theorem cut_complement_native_ordered_word_unique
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
    {B : BorderedGeometry.{u', v'}}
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
end

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


set_option quotPrecheck false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w u' v'
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements
open WP.V5.DenseGeometry.LengthSimplex

variable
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
    {B : BorderedGeometry.{u', v'}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))

include l₀ l Act ha

local notation "Words" => MulAction.orbit (MappingClass S.referencePeripheral M)
  (fun i => referenceWordClass (a i).deck)
local notation "interiorTuples" => {β : Fin r → B.curves.Primitive //
  (∀ i, B.curves.trace (β i) ⊆ intrinsicInterior B) ∧
    (fun i => referenceWordClass (primitiveReferenceWord ρ C (β i))) ∈ Words}

set_option maxHeartbeats 3500000 in
-- The orbit is evaluated at a given representation and fixed original core realization.
theorem cut_interior_word_equiv :
    ∃ f : interiorTuples ≃ Words, ∀ β,
      (f β).val = (fun i => referenceWordClass (primitiveReferenceWord ρ C (β.val i))) ∧
      (∀ i, SimpleTrace B (β.val i) ∧
        B.curves.length (β.val i) = referenceWordLength ρ ((f β).val i)) ∧
      Pairwise (fun i j => Disjoint (B.curves.trace (β.val i)) (B.curves.trace (β.val j))) := by
  let f : interiorTuples → Words := fun β => ⟨_, β.property.2⟩
  have hij : Injective f := by
    intro β δ he
    apply Subtype.ext
    funext i
    exact (primitiveReferenceWord_class_eq_iff ρ C _ _).mpr
      ((referenceWordClass_eq_iff _ _).mp (congrFun (congrArg Subtype.val he) i))
  have hreal := cut_complement_native_ordered_word_unique S L ρ l₀ l M Act a ha C
  have hsur : Surjective f := by
    intro w
    obtain ⟨β, ⟨hw, hi, _⟩, _⟩ := hreal w
    refine ⟨⟨β, fun i => (hi i).2.1, ?_⟩, Subtype.ext (funext hw)⟩
    exact (funext hw).symm ▸ w.property
  refine ⟨Equiv.ofBijective f ⟨hij, hsur⟩, ?_⟩
  intro β
  obtain ⟨δ, ⟨hw, hi, hd⟩, _⟩ := hreal (f β)
  have he : δ = β.val := by
    funext i
    exact (primitiveReferenceWord_class_eq_iff ρ C _ _).mpr
      ((referenceWordClass_eq_iff _ _).mp (hw i))
  subst δ
  exact ⟨rfl, fun i => ⟨(hi i).1, (hi i).2.2⟩, hd⟩

set_option maxHeartbeats 3500000 in
-- The finite native short-curve set bounds every coordinate of the simplex.
theorem cut_interior_word_simplex_card (b : ℝ) :
    positiveOrderedWordTest M (fun i => (a i).deck) ((simplex r b).indicator
      (fun _ => (1 : ℝ≥0∞))) (BorderedWP.toModuli ρ) =
    (Nat.card {β : interiorTuples // (∑ i, B.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  classical
  obtain ⟨f, hf⟩ := cut_interior_word_equiv S L ρ l₀ l M Act a ha C
  let U : Set interiorTuples := {β | (∑ i, B.curves.length (β.val i)) ≤ b}
  have hpos (β : B.curves.Primitive) : 0 ≤ B.curves.length β :=
    (B.curves.representative β).period_pos.le
  let j : U → (Fin r → (B.curves.short b : Set B.curves.Primitive)) := fun β i =>
    ⟨β.val.val i, (B.curves.mem_short b _).mpr
      ((Finset.single_le_sum (f := fun i => B.curves.length (β.val.val i))
        (fun i _ => hpos _) (Finset.mem_univ i)).trans β.property)⟩
  have : Finite U := Finite.of_injective j (fun β δ h =>
    Subtype.ext (Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun h i)))))
  let _ := Fintype.ofFinite U
  rw [positive_ordered_word_readout, ← f.tsum_eq]
  have ht : (∑' _β : U, (1 : ℝ≥0∞)) = (Nat.card U : ℝ≥0∞) := by
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  change _ = (Nat.card U : ℝ≥0∞)
  rw [← ht, tsum_subtype U (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun β => ?_
  have he : (fun i => referenceWordLength ρ ((f β).val i)) =
      (fun i => B.curves.length (β.val i)) := funext fun i => ((hf β).2.1 i).2.symm
  rw [he]
  have hm : (fun i => B.curves.length (β.val i)) ∈ simplex r b ↔ β ∈ U :=
    ⟨fun h => h.2, fun h => ⟨fun _ => hpos _, h⟩⟩
  simp only [Set.indicator, hm]

end WP.V5.Local.BorderedSource
end

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w u' v'
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements
open WP.V5.DenseGeometry.LengthSimplex

variable
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {Source : SourceBundle A hc}
    {g n r : ℕ} {hStable : WP.Stable g n}
    (W₀ : ClassicalWPSource Source)
    (S : ClassicalWPTypeSource Source g n hStable)
    (L : Fin n → ℝ) (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (l₀ : SL2Lift (Deck S.reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (Act : BorderedWP.InversePrecompositionAction S.referencePeripheral L S.markingGroup)
    (a : Fin r → PSLAxis S.reference.val) (ha : IsSimpleCut S.reference.val a)
    {B : BorderedGeometry.{u', v'}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))

include W₀ l₀ l Act ha

theorem cut_ordered_descriptor_simplex_card
    (D : MulticurveCutData n r) (I : (orderedReferenceDescriptor S l₀ a ha).Isomorphism D)
    (b : ℝ) :
    positiveOrderedWordTest S.markingGroup (fun i => (a i).deck) ((simplex r b).indicator
      (fun _ => (1 : ℝ≥0∞))) (BorderedWP.toModuli ρ) =
    (Nat.card {β : {γ : Fin r → B.curves.Primitive //
      (∀ i, B.curves.trace (γ i) ⊆ intrinsicInterior B) ∧
      markedOrderedDescriptor S l₀ D
        (fun i => referenceWordClass (primitiveReferenceWord ρ C (γ i)))} //
          (∑ i, B.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  have h : markedOrderedDescriptor S l₀ D =
      fun x => x ∈ MulAction.orbit (MappingClass S.referencePeripheral S.markingGroup)
        (fun i => referenceWordClass (a i).deck) := by
    funext x
    exact propext (marked_ordered_descriptor_iff_orbit W₀ S l₀ a ha D I x)
  rw [h]
  exact cut_interior_word_simplex_card S L ρ l₀ l S.markingGroup Act a ha C b

end WP.V5.Local.BorderedSource
end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.CoreCover
open WP.External.ShortFillingGeometry
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation
open WP.RandomGeometry WP.V5.Critical.DisjointPants WP.V5.DenseGeometry.LengthSimplex
universe u v w u' v' z

set_option maxHeartbeats 3500000 in
-- The parent and child charts, twist periods and relative kernels share dependent indices.
set_option maxRecDepth 6500 in
-- The inherited marking is represented by the complete adapted pants refinement.
theorem exists_placed_ordered_descriptor_law
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    (T : MulticurveTopology.{u, v, w, z} G H)
    {g n r k : ℕ} (o : T.Orbit g n r) (hg : Stable g n) (hn : 1 ≤ n) (e₀ : Fin r)
    (hk : k ≤ n) (s : Fin k → ℝ) (hs : ∀ i, 0 ≤ s i)
    (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    let D := T.cut o
    let L := activeBoundaryLengths hk s
    let hL := activeBoundaryLengths_nonneg hk s hs
    let S := W₀.typeData g n hg
    let P := S.referencePeripheral
    let μ := G.wpMeasure g n L
    let q := (Slices.typeSource g n hg).toOriginal L hL
    ∀ b : ℝ, ∃ count : G.Moduli g n L → ℝ≥0∞,
      Measurable count ∧
      (∫⁻ Y, count Y ∂(μ univ)⁻¹ • μ) = conditionalComplementOrbitIntegral T o hk s b ∧
      ∀ (Y : G.Moduli g n L) (ρ : BorderedWP.MarkedRepresentation P L),
        q (BorderedWP.toModuli ρ) = Y →
        ∀ (m : SL2Lift (Deck (BorderedWP.markedImage ρ)))
          [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
          (B : BorderedGeometry.{u', v'})
          (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ)),
        count Y = (Nat.card {β : {γ : Fin r → B.curves.Primitive //
          (∀ i, B.curves.trace (γ i) ⊆ intrinsicInterior B) ∧
          markedOrderedDescriptor S l D
            (fun i => referenceWordClass (primitiveReferenceWord ρ C (γ i)))} //
            (∑ i, B.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  classical
  intro D L hL S P μ q b
  obtain ⟨E, kept, ⟨I⟩, h⟩ :=
    exists_physical_marked_word_complement_law W₀ Slices T o hg hn e₀ hk s hs l
  let a := fun i => E.axis (kept i)
  have ha : IsSimpleCut S.reference.val a :=
    ⟨fun i => E.simple (kept i),
      fun i j hne => E.disjoint (kept i) (kept j) (kept.injective.ne hne)⟩
  have J : (orderedReferenceDescriptor S l a ha).Isomorphism D := I
  let f := (simplex r b).indicator (fun _ => (1 : ℝ≥0∞))
  let count (Y : G.Moduli g n L) :=
    positiveOrderedWordTest S.markingGroup (fun i => (a i).deck) f (q.symm Y)
  refine ⟨count, (h b).2.1, (h b).2.2, ?_⟩
  rintro Y ρ rfl m _ _ B C
  unfold count
  rw [q.symm_apply_apply]
  exact cut_ordered_descriptor_simplex_card W₀ S L ρ l m
    ((Slices.typeSource g n hg).family.action L hL) a ha C D J b

end WP.V5.GenuineChildCut
end

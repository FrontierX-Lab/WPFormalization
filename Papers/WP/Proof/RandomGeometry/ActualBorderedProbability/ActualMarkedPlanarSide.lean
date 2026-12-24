import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualReferencePlanarSide
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualMarkedPrimitiveClass

/-! The intrinsic fixed-word planar option reads exactly the physical
singleton cut on each actual marked surface, with its own labelled cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier WP.V5.Local.WPSource WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.MarkedReference WP.V5.Local.WordMinimum
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable {R : CofiniteSurfaceGroup} {g n : ℕ}
  {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (ρ : FN.MarkedRepresentation P)
  (k : SL2Lift (Deck (FN.markedImage ρ))) [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]

/-- The physical predicate is evaluated directly on the original native
one-waist descriptor of the actual primitive class on this surface. -/
def actualMarkedNativePlanarLabels (c : Classes.Primitive k.group) (S : Finset (Fin n)) : Prop :=
  ∃ (b : PSLAxis (FN.markedImage ρ))
    (hb : IsSimpleCut (FN.markedImage ρ) (fun _ : Fin 1 => b)),
    Classes.classOf k.group (nativePrimitiveAxis (FN.markedImage ρ) k b) = c ∧
      (originalSingletonCutData (R := cofiniteMarkedImage ρ)
        (markedImagePeripheral ρ) k b hb).PlanarSide 0 S

private theorem original_marked_geometric_action (F : ℍ ≃ₜ ℍ)
    (hF : ∀ (d : Deck R.val) (x : ℍ), F ((d : PSL2) • x) = ρ.val.hom d • F x) :
    ∀ (d : Deck R.val) (x : ℍ),
      F ((d : PSL2) • x) = (markedImageDeckEquiv ρ d : PSL2) • F x := hF

set_option maxHeartbeats 925000 in
-- The literal SL cut data are dependent on both coherent lifts and their cusp labels.
/-- Fixed reference words recover the genuine planar labels of their
original marked-image primitives on the same source quotient. -/
theorem actual_marked_native_planar_labels_iff
    (c : Classes.Primitive l.group) (S : Finset (Fin n)) :
    actualMarkedNativePlanarLabels ρ k (actualMarkedPrimitiveEquiv l ρ k c) S ↔
      referencePlanarLabels P l (referenceWordClass (nativeReferencePSLAxis R.val l c).deck) S := by
  let T := cofiniteMarkedImage ρ
  let Q := markedImagePeripheral ρ
  let f := markedImageDeckEquiv ρ
  let e := transportedReferenceWordEquiv f
  let a₀ := nativeReferencePSLAxis R.val l c
  let c₁ := actualMarkedPrimitiveEquiv l ρ k c
  obtain ⟨F,hF,hAct₀⟩ := ρ.property.marking
  have hAct := original_marked_geometric_action ρ F hAct₀
  have hCusp : ∀ j, ∃ d : Deck T.val, f (P.generator j) = d*Q.generator j*d⁻¹ := by
    intro j
    refine ⟨1,?_⟩
    simp only [one_mul,inv_one,mul_one,markedImagePeripheral_generator,Q,f]
  have hClass (b : PSLAxis T.val) :
      Classes.classOf k.group (nativePrimitiveAxis T.val k b) = c₁ ↔
        referenceWordClass b.deck = e (referenceWordClass a₀.deck) := by
    have hWord := actual_marked_primitive_class_word l ρ k c
    change referenceWordClass (nativeReferencePSLAxis T.val k c₁).deck =
      e (referenceWordClass a₀.deck) at hWord
    constructor
    · intro h
      rw [← hWord,← h,original_referenceWordClass_native_axis]
    · intro h
      apply native_reference_word_injective T.val k
      change referenceWordClass (nativeReferencePSLAxis T.val k
        (Classes.classOf k.group (nativePrimitiveAxis T.val k b))).deck =
        referenceWordClass (nativeReferencePSLAxis T.val k c₁).deck
      rwa [original_referenceWordClass_native_axis,hWord]
  have hInv (d : Deck T.val) (x : ℍ) :
      F.symm ((d : PSL2) • x) = (f.symm d : PSL2) • F.symm x := by
    apply F.injective
    rw [F.apply_symm_apply,hAct,f.apply_symm_apply,F.apply_symm_apply]
  have hTransfer (a : PSLAxis R.val) (b : PSLAxis T.val)
      (ha : IsSimpleCut R.val (fun _ : Fin 1 => a))
      (hb : IsSimpleCut T.val (fun _ : Fin 1 => b)) (hWord : b.deck = f a.deck) :
      (originalSingletonCutData P l a ha).PlanarSide 0 S ↔
        (originalSingletonCutData (R := T) Q k b hb).PlanarSide 0 S :=
    @original_singleton_planarSide_transport R T n P Q l k
      ‹DiscreteTopology l.group› ‹IsCancelSMul l.group ℍ›
      ‹DiscreteTopology k.group› ‹IsCancelSMul k.group ℍ›
      a b ha hb f hWord F hF hAct hCusp S
  constructor
  · rintro ⟨b,hb,hbC,hB⟩
    have hAx : IsAxial (f.symm b.deck : PSL2) := by
      apply (actual_marked_image_axial_iff ρ (f.symm b.deck)).mp
      change IsAxial (f (f.symm b.deck) : PSL2)
      rw [f.apply_symm_apply]
      exact ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
    obtain ⟨a,hA,ha⟩ := exists_geometrically_transported_simple_axes T.val R.val
      (fun _ : Fin 1 => b) hb f.symm F.symm hInv (fun _ => hAx)
    have ha₁ : IsSimpleCut R.val (fun _ : Fin 1 => a 0) :=
      ⟨fun _ => ha.1 0,fun i j h => (h (Subsingleton.elim i j)).elim⟩
    have hWord : b.deck = f (a 0).deck := by
      exact ((congrArg f (hA 0)).trans (f.apply_symm_apply b.deck)).symm
    refine ⟨a 0,ha₁,?_,?_⟩
    · apply e.injective
      change referenceWordClass (f (a 0).deck) = e (referenceWordClass a₀.deck)
      rw [← hWord]
      exact (hClass b).mp hbC
    · exact (hTransfer (a 0) b ha₁ hb hWord).mpr hB
  · rintro ⟨a,ha,hA,hPlanar⟩
    have hAx : IsAxial (f a.deck : PSL2) :=
      (actual_marked_image_axial_iff ρ a.deck).mpr
        ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
    obtain ⟨b,hB,hb⟩ := exists_geometrically_transported_simple_axes R.val T.val
      (fun _ : Fin 1 => a) ha f F hAct (fun _ => hAx)
    have hb₁ : IsSimpleCut T.val (fun _ : Fin 1 => b 0) :=
      ⟨fun _ => hb.1 0,fun i j h => (h (Subsingleton.elim i j)).elim⟩
    refine ⟨b 0,hb₁,(hClass (b 0)).mpr ?_,?_⟩
    · rw [hB 0]
      exact congrArg e hA
    · exact (hTransfer a (b 0) ha hb₁ (hB 0)).mp hPlanar

/-- The actual marked primitive option selects exactly the true original
labelled planar side in positive genus. -/
theorem actual_marked_native_planar_side_spec
    (D : ReferencePants R P g) (c : Classes.Primitive l.group) (S : Finset (Fin n)) :
    originalReferencePlanarSide P l g (referenceWordClass (nativeReferencePSLAxis R.val l c).deck) =
        some S ↔
      0 < g ∧ actualMarkedNativePlanarLabels ρ k (actualMarkedPrimitiveEquiv l ρ k c) S :=
  (originalReferencePlanarSide_spec P l D _ S).1.trans
    (and_congr_right fun _ => (actual_marked_native_planar_labels_iff l ρ k c S).symm)

/-- A returned physical side comes from a simple genuine projected axis
and has at least two labelled cusps. -/
theorem actual_marked_native_planar_side_simple_stable
    (D : ReferencePants R P g) (c : Classes.Primitive l.group) (S : Finset (Fin n))
    (h : originalReferencePlanarSide P l g
      (referenceWordClass (nativeReferencePSLAxis R.val l c).deck) = some S) :
    let b := Classes.representative k.group (actualMarkedPrimitiveEquiv l ρ k c)
    Set.InjOn (OrbitSurface.projection k.group ∘ b.axis) (Ico 0 b.period) ∧ 2 ≤ S.card := by
  obtain ⟨b,hb,hC,_⟩ := ((actual_marked_native_planar_side_spec l ρ k D c S).mp h).2
  have hSimple := (prescribedNativeTuple_simple_disjoint (FN.markedImage ρ)
    k (fun _ : Fin 1 => b) hb).2.1 0
  change Set.InjOn (OrbitSurface.projection k.group ∘
    (Classes.representative k.group
      (Classes.classOf k.group (nativePrimitiveAxis (FN.markedImage ρ) k b))).axis)
    (Ico 0 (Classes.length k.group
      (Classes.classOf k.group (nativePrimitiveAxis (FN.markedImage ρ) k b)))) at hSimple
  rw [hC] at hSimple
  exact ⟨hSimple,(originalReferencePlanarSide_spec P l D _ S).2 h⟩

end WP.V5.GenuineChildCut

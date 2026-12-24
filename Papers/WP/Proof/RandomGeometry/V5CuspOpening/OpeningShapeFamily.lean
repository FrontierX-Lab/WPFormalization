import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningCanonicalMarking
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningRebase
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceFamily
import Papers.WP.Proof.Local.BorderedSource.SliceSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPRealizesLabelledCode

/-! Continuity of the one-boundary representation over every strict
angular cell. The physical words vary continuously in one fixed reference,
including after re-marking by the original WP dictionary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening WP.V5.DenseGeometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot SideDevelopment CyclicReroot FiniteForestCoding OpeningHead

private theorem fixed_leaf_address (s : Shape) (x : Coordinates s) (i : LeafIndex s) :
    (actualLeafIndexEquiv ⟨s, x⟩ i).val.val =
      vertexAddress s (vertexPartitionEquiv s (.inr i)) := by
  change (vertexIndexToAddress ⟨s, x⟩ (vertexPartitionEquiv s (.inr i))).val =
    vertexAddress s (vertexPartitionEquiv s (.inr i))
  rcases vertexPartitionEquiv s (.inr i) with _ | _ <;> rfl

private theorem opening_word_leaf {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (i : LeafIndex s) (d : ℝ) (hd : 0 ≤ d) :
    (openingFoldRepresentation R d hd).hom (actualFiniteShapeWordEquiv x R (FreeGroup.of i)) =
      openingFoldGenerator R.geometry.atlas d (actualLeafIndexEquiv ⟨s, x⟩ i) := by
  let v := actualLeafIndexEquiv ⟨s, x⟩ i
  have he : openingFoldHom R.geometry.atlas 0 (FreeGroup.of v) =
      (actualFiniteShapeWordEquiv x R (FreeGroup.of i) : PSL2) := by
    rw [actual_finite_shape_word_equiv_leaf,openingFoldHom,FreeGroup.lift_apply_of,
      openingFoldGenerator_zero]
    rfl
  have h := opening_marking_on_word R.geometry.atlas R.geometry.holonomy d hd _ _ he
  rw [openingFoldHom,FreeGroup.lift_apply_of] at h
  exact h

theorem continuous_opening_shape_word {s : Shape}
    (x : Coordinates s) (R : FiniteRealization ⟨s, x⟩)
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y}, FiniteRealization ⟨s, y.val⟩)
    {d : ℝ} (hd : 0 ≤ d) (a : Deck (openingOldReference R).val) :
    Continuous (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
      (openingFoldRepresentation (S y) d hd).hom
        (actualFiniteCommonShapeDeckChange x y.val R (S y) a)) := by
  obtain ⟨w,rfl⟩ := (actualFiniteShapeWordEquiv x R).surjective a
  simp only [actualFiniteCommonShapeDeckChange,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
  have h (i : LeafIndex s) :
      Continuous (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
        (openingFoldRepresentation (S y) d hd).hom
          (actualFiniteShapeWordEquiv y.val (S y) (FreeGroup.of i))) := by
    have he : (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
        (openingFoldRepresentation (S y) d hd).hom
          (actualFiniteShapeWordEquiv y.val (S y) (FreeGroup.of i))) =
        (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
          openingFoldGenerator (S y).geometry.atlas d (actualLeafIndexEquiv ⟨s,y.val⟩ i)) :=
      funext fun y => opening_word_leaf y.val (S y) i d hd
    rw [he]
    by_cases h0 : vertexAddress s (vertexPartitionEquiv s (.inr i)) = none
    · have hRoot (z : Coordinates s) : (actualLeafIndexEquiv ⟨s, z⟩ i).val = rootVertex _ :=
        Subtype.ext ((fixed_leaf_address s z i).trans h0)
      simp only [openingFoldGenerator,ite_eq_left (hRoot _)]
      exact continuous_const
    · have hRoot (z : Coordinates s) : (actualLeafIndexEquiv ⟨s, z⟩ i).val ≠ rootVertex _ :=
        fun he => h0 ((fixed_leaf_address s z i).symm.trans (congrArg Subtype.val he))
      simp only [openingFoldGenerator,ite_eq_right (hRoot _)]
      let eval (ρ : Representation (openingOldReference R))
          (b : Deck (openingOldReference R).val) := ρ.hom b
      have hEval : Continuous eval := continuous_induced_dom
      have hCont := (continuous_apply (actualFiniteShapeWordEquiv x R (FreeGroup.of i))).comp
        (hEval.comp (continuous_actual_finite_common_shape_representation x R S))
      apply hCont.congr
      intro y
      change (actualFiniteCommonShapeRepresentation x y.val R (S y)).hom
        (actualFiniteShapeWordEquiv x R (FreeGroup.of i)) = _
      rw [actual_finite_common_shape_representation_word,actual_finite_shape_word_equiv_leaf]
      rfl
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one] using (continuous_const : Continuous
      (fun _ : {y : Coordinates s // StrictAdmissible 0 s y} => (1 : PSL2)))
  | of i => exact h i
  | inv_of i _ =>
    convert (h i).inv using 1
    funext y
    simp only [map_inv,Pi.inv_apply]
  | mul a b ha hb =>
    convert ha.mul hb using 1
    funext y
    simp only [map_mul,Pi.mul_apply]

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

set_option maxHeartbeats 1500000 in
-- Both angle-dependent finite deck equivalences unfold in this passage to one marked family.
/-- The actual opened chart on a strict cell in a single fixed WP
reference. Its labelled marked surface is the literal opened image. -/
theorem exists_positive_marked_shape_family {s : Shape}
    (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (R : @ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩ (inst x))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs)
    (p : Equiv.Perm (Fin s.numLeaves)) {L : ℝ} (hL : 0 < L) :
    ∃ (E : Deck W.reference.val ≃* Deck (openingOldReference R.val).val)
      (f : {y : Coordinates s // StrictAdmissible 0 s y} →
        BorderedWP.MarkedRepresentation W.referencePeripheral
          (oneBoundaryLengths (s.numLeaves + 2) L)),
      Continuous f ∧ (∀ j, IsConj (E (W.referencePeripheral.generator j))
        (R.val.cusps.peripheral.generator (labelMap s.numLeaves p j))) ∧ ∀ y,
      (∀ a, (f y).val.hom a =
        (openingFoldRepresentation (S y).val (openingStrength L) (openingStrength_pos hL).le).hom
          (actualFiniteCommonShapeDeckChange x y.val R.val (S y).val (E a))) ∧
      (f y).val.hom.range =
        (openingFoldSurfaceGroup (S y).val.geometry.atlas (openingStrength L)
          (openingStrength_pos hL).le).val.group := by
  let σ := actualFiniteCuspLabelEquiv s.numLeaves p
  have hσ : σ 0 = 0 := by
    change labelMap s.numLeaves p 0 = 0
    simp [labelMap]
  have hLen (i : Fin (s.numLeaves + 2)) :
      oneBoundaryLengths _ L (σ i) = oneBoundaryLengths _ L i := by
    have he : (σ i).val = 0 ↔ i.val = 0 :=
      ⟨fun h => congrArg Fin.val (σ.injective ((Fin.ext h : σ i = 0).trans hσ.symm)),
       fun h => congrArg Fin.val ((congrArg σ (Fin.ext h : i = 0)).trans hσ)⟩
    simp only [oneBoundaryLengths,he]
  obtain ⟨E,ρ,hE,hLabels⟩ := exists_actual_finite_wp_reference_marking_reindexed R.val W σ
  let Y := {y : Coordinates s // StrictAdmissible 0 s y}
  let J (y : Y) := actualFiniteCommonShapeDeckChange x y.val R.val (S y).val
  let η (y : Y) := canonicalOpeningMarkedRepresentation ⟨⟨s,y.val⟩,y.property⟩ (S y).val hL
  have hExist (y : Y) :
      ∃ ν : BorderedWP.MarkedRepresentation W.referencePeripheral
          (oneBoundaryLengths (s.numLeaves + 2) L),
        (∀ a, ν.val.hom a = (η y).val.hom (J y (E a))) ∧
          BorderedWP.markedImage ν = BorderedWP.markedImage (η y) := by
    let ψ := @actualFiniteWPSourceFixedMarkedShape s x y.val hx y.property
      (inst x) (inst y.val) R (S y) W.reference W.referencePeripheral E ρ hE
    refine rebase_mixed_opening W.referencePeripheral (S y).val.cusps.peripheral σ
      (E.trans (J y)) ψ (fun _ => rfl) ?_ (η y) hLen
    intro i
    have hP := @actual_finite_common_shape_deck_change_peripherals s x y.val hx y.property
      (inst x) (inst y.val) R (S y) (σ i)
    obtain ⟨c,hc⟩ := isConj_iff.mp (hLabels i)
    apply isConj_iff.mpr
    refine ⟨J y c,?_⟩
    have h := congrArg (J y) hc
    rw [map_mul,map_mul,map_inv] at h
    exact h.trans hP
  choose f hf hI using hExist
  refine ⟨E,f,?_,hLabels,fun y => ⟨hf y,?_⟩⟩
  · apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro a
    exact (continuous_opening_shape_word x R.val (fun y => (S y).val)
      (openingStrength_pos hL).le (E a)).congr (fun y => (hf y a).symm)
  · have hRange : (f y).val.hom.range = (η y).val.hom.range :=
      congrArg (fun Γ : SurfaceGroup => Γ.val.group) (hI y)
    exact hRange.trans (openingFoldRepresentation_range _ _ _)

end WP.V5.Brownian.BC.FiniteForestGeometry

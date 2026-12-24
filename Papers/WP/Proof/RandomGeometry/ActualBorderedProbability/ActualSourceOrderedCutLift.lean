import Papers.WP.Proof.Local.WordMinimum.Axis
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Geometry.ActualCompleteBorderedMatrixLift
import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Local.WeilPetersson.ActualCofiniteQuotientSource
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! The original ambient primitive map and the prescribed PSL cut map use
the same actual deck element and physical axis in a coherent matrix lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WordMinimum WP.V5.Stage1.CoherentLift
open WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge CompleteFiniteType

universe u v

/-- The two original lifts of a primitive source axis have the same deck
translation in the physical matrix action. -/
theorem actual_source_axisToSL_deck_eq_nativePrimitiveAxis
    (S : QuotientSurface.{u}) (h : DeckRegularity S) (l : SL2Lift (sourceDeck S))
    (a : PrimitiveAxis S.Γ S.domain) :
    (axisToSL S l a).deck = (nativePrimitiveAxis (sourceGroup S h) l (axisToPSL S h a)).deck := by
  let : IsCancelSMul l.group ℍ := source_lift_free S l
  let E := MulEquiv.subgroupCongr (source_deck_image_eq S l)
  apply E.injective
  change E (E.symm a.deck) =
    E (deckEquiv l.group (l.equivalence.symm ((sourceDeckEquiv S).symm a.deck)))
  rw [E.apply_symm_apply]
  apply Subtype.ext
  apply IsometryEquiv.ext
  intro z
  change a.deck.val z =
    (deckEquiv l.group (l.equivalence.symm ((sourceDeckEquiv S).symm a.deck))).val z
  rw [deckEquiv_apply, ←sourceDeckLiftEquiv_action]
  change a.deck.val z =
    (sourceDeckEquiv S (l.equivalence (l.equivalence.symm ((sourceDeckEquiv S).symm a.deck)))).val z
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

/-- The primitive class used by the original source window is literally the
class prescribed by its physical PSL axis in the same lift. -/
theorem actual_source_primitiveEquiv_eq_nativePrimitiveAxis
    (S : QuotientSurface.{u}) (h : DeckRegularity S) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u, v} S) (l : SL2Lift (sourceDeck S)) (c : C.Primitive) :
    primitiveEquiv S hc C l c =
      Classes.classOf l.group
        (nativePrimitiveAxis (sourceGroup S h) l (axisToPSL S h (C.representative c))) := by
  change Classes.classOf l.group (axisToSL S l (C.representative c)) = _
  apply (Classes.class_eq_iff l.group _ _).mpr
  exact ⟨1,Or.inl (by simpa only [one_mul,inv_one,mul_one] using
    (actual_source_axisToSL_deck_eq_nativePrimitiveAxis S h l (C.representative c)).symm)⟩

/-- When the complete source was built from a native lift, reading its
primitive through that lift returns the original class. -/
theorem actual_complete_primitiveEquiv_originalMatrixLift
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (c : Classes.Primitive Δ) :
    let B := completeBorderedGeometry Δ hf
    primitiveEquiv B.surface rfl B.curves
      (completeBorderedGeometry_originalMatrixLift Δ hf) c = c := by
  intro B
  exact Classes.class_representative Δ c

/-- Reading the same actual complete primitive through its native source
lift yields the same physical PSL axis, including its oriented deck. -/
theorem actual_complete_originalMatrixLift_axisToPSL
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (c : Classes.Primitive Δ) :
    let B := completeBorderedGeometry Δ hf
    let m := completeBorderedGeometry_originalMatrixLift Δ hf
    letI : DiscreteTopology m.group := ‹DiscreteTopology Δ›
    letI : IsCancelSMul m.group ℍ := ‹IsCancelSMul Δ ℍ›
    ∀ h : DeckRegularity B.surface,
      axisToPSL B.surface h (B.curves.representative c) =
        nativeReferencePSLAxis (sourceGroup B.surface h) m c := by
  intro B m h
  unfold axisToPSL nativeReferencePSLAxis
  dsimp only [MulEquiv.trans_apply]
  congr 1
  change (sourceDeckEquiv B.surface).symm (Classes.representative Δ c).deck =
    (sourceDeckEquiv B.surface).symm
      (deckEquiv Δ ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
  rw [(deckEquiv Δ).apply_symm_apply]

section OriginalCuspAtlas

open WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof WP.Geometry.HyperbolicCusps

variable {n : ℕ} (Γ : CofiniteSurfaceGroup) (C : LabelledCuspGeometry Γ.val n)
local instance originalSourceCuspLiftDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance originalSourceCuspLiftFree : IsCancelSMul C.lift.group ℍ := C.free
local notation "B" => actualCofiniteQuotientSource Γ C
local notation "hR" => actualCofiniteQuotientSource_regularity Γ C
local notation "m" => completeBorderedGeometry_originalMatrixLift C.lift.group
  (actual_reference_native_finite_area Γ C.lift)

private theorem peripheral_generator_coe_transport {D E : SurfaceGroup}
    (h : D = E) (D₀ : LabelledCuspGeometry D n) (i : Fin n) :
    (((h ▸ D₀ : LabelledCuspGeometry E n).peripheral.generator i : Deck E) : PSL2) =
      (D₀.peripheral.generator i : PSL2) := by
  cases h
  rfl

/-- The original ambient source lift of this complete native model keeps
each of its labelled cusp classes exactly. -/
theorem actual_cofinite_originalMatrixLift_cusp_equiv :
    letI : DiscreteTopology (m).group := C.discrete
    letI : IsCancelSMul (m).group ℍ := C.free
    peripheralCuspClassEquiv (sourceGroup (B).surface hR) m
      (actualCofiniteQuotientSource_groupCusps Γ C hR).peripheral =
    peripheralCuspClassEquiv Γ.val C.lift C.peripheral := by
  dsimp only
  let : DiscreteTopology (m).group := C.discrete
  let : IsCancelSMul (m).group ℍ := C.free
  let Λ := sourceGroup (B).surface hR
  let Q := (actualCofiniteQuotientSource_groupCusps Γ C hR).peripheral
  have hProjection (b : C.lift.group) :
      ((m).equivalence b : PSL2) = (C.lift.equivalence b : PSL2) :=
    ((m).projects b).symm.trans (C.lift.projects b)
  ext j
  let p := peripheralPrimitive Λ m Q j
  let q := peripheralPrimitive Γ.val C.lift C.peripheral j
  change Quotient.mk _ p = Quotient.mk _ q
  congr 1
  apply Subtype.ext
  apply C.lift.equivalence.injective
  apply Subtype.ext
  change (C.lift.equivalence p.val : PSL2) = (C.lift.equivalence q.val : PSL2)
  have hp : (m).equivalence p.val = Q.generator j := (m).equivalence.apply_symm_apply _
  have hq : C.lift.equivalence q.val = C.peripheral.generator j :=
    C.lift.equivalence.apply_symm_apply _
  rw [←hProjection p.val,hp,hq]
  exact peripheral_generator_coe_transport
    (actualCofiniteQuotientSource_group Γ C hR).symm C j

end OriginalCuspAtlas

end WP.V5.GenuineChildCut

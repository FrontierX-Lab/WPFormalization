import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualPlanarCount
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualMarkedPlanarSide
import Papers.WP.Proof.Local.WeilPetersson.ActualCofiniteQuotientSource

/-! Original curve statistics on the same selected complete hyperbolic
quotient and cusp atlas as the original WP probability space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.MarkedReference WP.V5.Local.WPSource WP.V5.Local.WordMinimum
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (ρ : FN.MarkedRepresentation P) (C : LabelledCuspGeometry (FN.markedImage ρ) n)

local notation "B" => actualCofiniteQuotientSource (cofiniteMarkedImage ρ) C

/-- Simplicity is checked on the whole primitive period of the original
projected geodesic of the selected complete surface. -/
def actualCofiniteCurveSimple (c : (B).curves.Primitive) : Prop :=
  InjOn ((B).surface.project ∘ ((B).curves.representative c).axis)
    (Ico 0 ((B).curves.length c))

/-- Original labelled planar-side option on the literal primitive type
of the selected complete quotient. -/
def actualCofiniteCurvePlanarSide (g : ℕ) (c : (B).curves.Primitive) : Option (Finset (Fin n)) :=
  let : IsCancelSMul C.lift.group ℍ := C.free
  let e := actualMarkedPrimitiveEquiv l ρ C.lift
  originalReferencePlanarSide P l g
    (referenceWordClass (nativeReferencePSLAxis R.val l (e.symm c)).deck)

private theorem actual_cofinite_curve_planarSide_equiv
    (c : Classes.Primitive l.group) :
    let : IsCancelSMul C.lift.group ℍ := C.free
    actualCofiniteCurvePlanarSide (g := g) l ρ C (actualMarkedPrimitiveEquiv l ρ C.lift c) =
      originalReferencePlanarSide P l g
        (referenceWordClass (nativeReferencePSLAxis R.val l c).deck) :=
  by
    dsimp only
    let : IsCancelSMul C.lift.group ℍ := C.free
    exact congrArg (fun a => originalReferencePlanarSide P l g
      (referenceWordClass (nativeReferencePSLAxis R.val l a).deck))
      ((actualMarkedPrimitiveEquiv l ρ C.lift).symm_apply_apply c)

/-- Returned labels are read from the literal singleton physical cut on
the selected quotient using the same cusp peripheral system. -/
theorem actual_cofinite_curve_planarSide_literal
    (D : ReferencePants R P g) (hC : C.peripheral = markedImagePeripheral ρ)
    (c : (B).curves.Primitive) (S : Finset (Fin n)) :
    let : IsCancelSMul C.lift.group ℍ := C.free
    let : DiscreteTopology C.lift.group := C.discrete
    actualCofiniteCurvePlanarSide (g := g) l ρ C c = some S ↔ 0 < g ∧
      ∃ (b : PSLAxis (FN.markedImage ρ))
        (hb : IsSimpleCut (FN.markedImage ρ) (fun _ : Fin 1 => b)),
        Classes.classOf C.lift.group (nativePrimitiveAxis (FN.markedImage ρ) C.lift b) = c ∧
          (originalSingletonCutData (R := cofiniteMarkedImage ρ)
            C.peripheral C.lift b hb).PlanarSide 0 S := by
  dsimp only
  let : IsCancelSMul C.lift.group ℍ := C.free
  let : DiscreteTopology C.lift.group := C.discrete
  let e := actualMarkedPrimitiveEquiv l ρ C.lift
  change _ ↔ _
  obtain ⟨a,ha⟩ := e.surjective c
  rw [← ha,actual_cofinite_curve_planarSide_equiv]
  have h := actual_marked_native_planar_side_spec l ρ C.lift D a S
  exact h.trans (and_congr_right fun _ => by
    rw [hC]
    rfl)

/-- A returned original planar side is simple and stable, with at least
two genuine labelled cusps. -/
theorem actual_cofinite_curve_planarSide_simple_stable
    (D : ReferencePants R P g) (c : (B).curves.Primitive) (S : Finset (Fin n))
    (h : actualCofiniteCurvePlanarSide (g := g) l ρ C c = some S) :
    actualCofiniteCurveSimple ρ C c ∧ 2 ≤ S.card := by
  let : IsCancelSMul C.lift.group ℍ := C.free
  let : DiscreteTopology C.lift.group := C.discrete
  let e := actualMarkedPrimitiveEquiv l ρ C.lift
  obtain ⟨a,rfl⟩ := e.surjective c
  rw [actual_cofinite_curve_planarSide_equiv] at h
  exact actual_marked_native_planar_side_simple_stable l ρ C.lift D a S h

section Family

variable {X : Type*} [MeasurableSpace X]
  (s : X → FN.MarkedRepresentation P) (Cₛ : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n)
local notation "Bₛ" x => actualCofiniteQuotientSource (cofiniteMarkedImage (s x)) (Cₛ x)

omit [DiscreteTopology l.group] in
private theorem measurable_selected_cofinite_count (hs : Measurable s) (L : ℝ)
    (p : Classes.Primitive l.group → Prop) (q : ∀ x, (Bₛ x).curves.Primitive → Prop)
    (hq : ∀ (x : X) (c : Classes.Primitive l.group),
      let : IsCancelSMul (Cₛ x).lift.group ℍ := (Cₛ x).free
      q x (actualMarkedPrimitiveEquiv l (s x) (Cₛ x).lift c) ↔ p c) :
    Measurable (fun x => Nat.card {c : (Bₛ x).curves.Primitive //
      (Bₛ x).curves.length c ≤ L ∧ q x c}) := by
  have h := (measurable_actual_marked_primitive_prefix (P := P) l p L).comp hs
  convert h using 1
  funext x
  let : IsCancelSMul (Cₛ x).lift.group ℍ := (Cₛ x).free
  let k := (Cₛ x).lift
  let e := actualMarkedPrimitiveEquiv l (s x) k
  exact Nat.card_congr (e.subtypeEquiv (fun c => by
    change (_ ∧ p c) ↔ Classes.length k.group (e c) ≤ L ∧ q x (e c)
    have hh : q x (e c) ↔ p c := hq x c
    exact and_congr (by rw [actual_marked_primitive_equiv_length l (s x) k c]) hh.symm)).symm

omit [DiscreteTopology l.group] in
include l in
/-- The total primitive count on the original selected source is Borel. -/
theorem measurable_actual_selected_cofinite_primitive_count (hs : Measurable s) (L : ℝ) :
    Measurable (fun x => Nat.card {c : (Bₛ x).curves.Primitive //
      (Bₛ x).curves.length c ≤ L}) := by
  simpa only [and_true] using measurable_selected_cofinite_count l s Cₛ hs L
    (fun _ => True) (fun _ _ => True) (fun _ _ => Iff.rfl)

/-- Each labelled planar curve count on the same original source is Borel. -/
theorem measurable_actual_selected_cofinite_planar_count (hs : Measurable s) (m : ℕ) (L : ℝ) :
    Measurable (fun x => Nat.card {c : (Bₛ x).curves.Primitive //
      (Bₛ x).curves.length c ≤ L ∧ ∃ S : Finset (Fin n),
        actualCofiniteCurvePlanarSide (g := g) l (s x) (Cₛ x) c = some S ∧ S.card = m}) := by
  apply measurable_selected_cofinite_count l s Cₛ hs L (fun a =>
    ∃ S : Finset (Fin n),
      originalReferencePlanarSide P l g
        (referenceWordClass (nativeReferencePSLAxis R.val l a).deck) = some S ∧ S.card = m)
  intro x c
  dsimp only
  rw [actual_cofinite_curve_planarSide_equiv]

end Family

end WP.V5.GenuineChildCut

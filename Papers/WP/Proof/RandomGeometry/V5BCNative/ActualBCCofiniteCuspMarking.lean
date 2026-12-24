import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedEscapingEndCatalogue
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuspEscapingCircuit
import Papers.WP.Proof.Local.CoreEndsDictionary.PeripheralLift
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource

/-! The true native marking of a cofinite model transports its actual cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.Joint
open WP.V5.Local.CoreEndsDictionary WP.V5.BoundaryRelabelProposal WP.V5.ReindexedCut
open WP.V5.Local.MarkedReference (plane_isotopicToIdentity_composition)
open WP.V5.Local.ConformalWitness.CuspEscape

/-- Equip the original cofinite target with an actual geometric marking,
with its cusp labels at the same named reference classes. -/
theorem exists_bc_labelled_cofinite_marking {n : ℕ}
    (R T : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
    (C : LabelledCuspGeometry T.val n) (h : OrbitSurface R.val ≃ₜ OrbitSurface T.val) :
    ∃ (E : Deck R.val ≃* Deck T.val) (ρ : MarkedRepresentation P),
      (∀ a, ρ.val.hom a = (E a : PSL2)) ∧
      ∀ j, pslConjugateOrInverse (E (P.generator j)) (C.peripheral.generator j) := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let d j := peripheralLift T.val C.lift C.peripheral j
  have hd (j : Fin n) : C.lift.equivalence (d j) = C.peripheral.generator j :=
    C.lift.equivalence.apply_symm_apply _
  have hPrim (j : Fin n) (a : C.lift.group) (m : ℕ) (hm : 2 ≤ m) : a ^ m ≠ d j :=
    (peripheralLift_primitive T.val C.lift C.peripheral j).2 a m hm
  have hDistinct (i j : Fin n) (hij : i ≠ j) :
      ¬pslConjugateOrInverse (C.lift.equivalence (d i)) (C.lift.equivalence (d j)) := by
    rw [hd i, hd j]
    exact C.peripheral.distinct i j hij
  have hEsc (j : Fin n) (K : Set (WP.Geometry.HyperbolicModel.OrbitSurface C.lift.group))
      (hK : IsCompact K) : ∃ (x : ℍ) (p : Path x (d j • x)), ∀ t,
        WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group (p t) ∉ K :=
    actual_primitive_parabolic_escaping_circuit C.lift.group (d j)
      (peripheralPrimitive T.val C.lift C.peripheral j).property K hK
  obtain ⟨F,e,σ,hIso,hEquiv,hLabel⟩ :=
    exists_oriented_marking_matching_escaping_ends R T.val P C.lift h d hPrim hDistinct hEsc
  obtain ⟨r⟩ := nonempty_peripheralRelabelling P σ
  let E := r.deck.trans e
  let ρ : Representation R := ⟨(Deck T.val).subtype.comp E.toMonoidHom⟩
  have hL (j : Fin n) : pslConjugateOrInverse (E (P.generator j)) (C.peripheral.generator j) := by
    rw [← hd j]
    exact pslConjugate_trans
      (pslConjugate_symm (pslConjugateOrInverse_map e (r.peripheral j))) (hLabel j)
  have hRange : ρ.hom.range = Deck T.val := by
    change ((Deck T.val).subtype.comp E.toMonoidHom).range = _
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr E.surjective,
      Subgroup.map_top, Subgroup.range_subtype]
  have hDisc : DiscreteTopology ρ.hom.range := hRange.symm ▸ T.val.property.1
  have hTF : TorsionFree ρ.hom.range := hRange.symm ▸ T.val.property.2
  have hImage : representationImage R ρ hDisc hTF = T.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg (fun S : Subgroup PSL2 => (S : Set PSL2)) hRange
  have hCusps (b : Deck R.val) : IsParabolicPSL (ρ.hom b) ↔ IsParabolicPSL (b : PSL2) := by
    change IsParabolicPSL (E b : PSL2) ↔ _
    rw [C.peripheral.complete (E b), P.complete b]
    change (∃ i, PowerClass (C.peripheral.generator i) (E b)) ↔ ∃ i, PowerClass (P.generator i) b
    exact exists_congr fun i => (powerClass_of_conjugateOrInverse _ _ _ (hL i)).trans
      (powerClass_equiv E _ b)
  have hMark : HasGeometricMarking R ρ := by
    refine ⟨r.lift.trans F,plane_isotopicToIdentity_composition r.lift_isotopy hIso,?_⟩
    intro b z
    change F (r.lift ((b : PSL2) • z)) = (e (r.deck b) : PSL2) • F (r.lift z)
    rw [r.lift_equivariant,hEquiv]
  exact ⟨E,⟨ρ,⟨Subtype.val_injective.comp E.injective,hDisc,hTF,hImage.symm ▸ T.property,
    hCusps,hMark⟩⟩,fun _ => rfl,hL⟩

end WP.V5.Brownian.BC.FiniteForestGeometry

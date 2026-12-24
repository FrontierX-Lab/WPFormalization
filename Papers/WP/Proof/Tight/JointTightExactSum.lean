import Papers.WP.Proof.Tight.JointTightStatic
import Papers.WP.Proof.Tight.JointTightAssignedParent
import Papers.WP.Proof.Tight.JointTightOrdered

/-! Exact count of the marked tuples of a prescribed ordered cut type.
The stabilizer fixes every slot and the same marking acts on all tests. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightExactSum
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g p n k : ℕ}

variable (hg : Stable g (p + n)) (Slices : ClassicalBorderedSlices W₀)
    (L : Fin p → ℝ) (K : Fin n → ℝ) (hA : ∀ i, 0 ≤ Fin.append L K i)

local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g (p + n) hg
local notation "A₀" => Fin.append L K
local notation "X₀" => MarkedClass (P₀) (A₀)
local notation "M₀" => (S₀).markingGroup
local notation "B₀" => (N₀).family.action (A₀) hA
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2

set_option maxHeartbeats 1800000 in
-- Keep the original chart and the transported parent on the same mixed length face.
theorem term_weight (E : ReferencePants (R₀) (P₀) g)
    (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin k ↪ Fin (pantsDimension g (p + n)))
    (a : PeripheralRelabelling (P₀) 1) (F : (Fin k → ℝ) → ℝ≥0∞)
    (ρ : MarkedRepresentation (P₀) (A₀)) :
    TightOrdered.weight hg (fun i =>
      CuspTransfer.send a.deck.toMonoidHom (referenceUnorientedWord (E.axis (j i)).deck)) F
      (toMarkedClass ρ) =
    TightAssignedParent.weight C j F (toMarkedClass (a.move (P₀) (A₀) ρ)) := by
  let w := fun i =>
    CuspTransfer.send a.deck.toMonoidHom (referenceUnorientedWord (E.axis (j i)).deck)
  let x := toMarkedClass ρ
  let y := toMarkedClass (a.move (P₀) (A₀) ρ)
  have he : y ∈ {z : X₀ | TightAssignedParent.accepts (E.axis ∘ j) z} ↔
      x ∈ {z : X₀ | TightOrdered.admissible hg w z} := by
    change TightAssignedParent.accepts (E.axis ∘ j) y ↔ TightOrdered.admissible hg w x
    dsimp only [TightAssignedParent.accepts, TightOrdered.admissible, w, x, y,
      Function.comp_apply]
    rw [TightCutKernel.relabel a (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) p ρ,
      TightStatic.motion a (fun i => referenceUnorientedWord (E.axis (j i)).deck)]
    simp_rw [TightMotion.wins]
  have hlen : (fun i => TightWords.length x (w i)) = TightAssignedParent.radii C j y := by
    funext i
    dsimp only [w, x, y, TightAssignedParent.radii]
    rw [← TightMotion.length, C.actualLength, TightWords.physical]
  change TightOrdered.weight hg w F x = TightAssignedParent.weight C j F y
  by_cases h : x ∈ {z : X₀ | TightOrdered.admissible hg w z}
  · rw [TightOrdered.weight, TightAssignedParent.weight, indicator_of_mem h,
      indicator_of_mem (he.mpr h), hlen]
  rw [TightOrdered.weight, TightAssignedParent.weight, indicator_of_notMem h,
    indicator_of_notMem (mt he.mp h)]

set_option maxHeartbeats 2200000 in
-- A coset representative transports all entries simultaneously.
theorem representative (E : ReferencePants (R₀) (P₀) g)
    (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin k ↪ Fin (pantsDimension g (p + n)))
    (f : MappingClass (P₀) (M₀)) (F : (Fin k → ℝ) → ℝ≥0∞) (q : X₀) :
    TightOrdered.weight hg (f • (fun i => referenceWordClass (E.axis (j i)).deck)) F q =
    TightAssignedParent.weight C j F (BorderedWP.move (P₀) _ (B₀) f⁻¹ q) := by
  let _ := (M₀).inner_normal
  obtain ⟨d, hd⟩ := QuotientGroup.mk_surjective f
  have hm : mappingClassOf (P₀) (M₀) d = f := hd
  have ha := ((M₀).geometric_mem d.val).mp d.property
  obtain ⟨T, hT, hE⟩ := ha.2
  let a : PeripheralRelabelling (P₀) 1 :=
    { deck := d.val
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := T
      lift_isotopy := hT
      lift_equivariant := hE }
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hx : toMarkedClass ρ = q := hρ
  rw [← hx, ← hm, ← map_inv, BorderedWP.move, (B₀).on_representatives]
  exact term_weight hg L K E C j a F ρ

set_option maxHeartbeats 2800000 in
-- The native descriptor and the word orbit share the same coherent lift.
theorem hCount (E : ReferencePants (R₀) (P₀) g)
    (C : MeasurablePhysicalFNCoordinates E (A₀))
    (j : Fin k ↪ Fin (pantsDimension g (p + n)))
    (D : MulticurveCutData (p + n) k)
    (hD : Nonempty ((TightDescriptor.diagram hg (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism D))
    (F : (Fin k → ℝ) → ℝ≥0∞) (q : X₀) :
    TightOrdered.count hg D F q = TightAssignedParent.count hg Slices L K hA E C j F q := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  obtain ⟨I⟩ := hD
  let G := MappingClass (P₀) (M₀)
  let O := MulAction.orbit G (fun i => referenceWordClass (E.axis (j i)).deck)
  have hp (w : Fin k → ReferenceUnorientedWord (R₀)) :
      TightOrdered.Pattern hg D w ↔ (fun i => w i) ∈ O :=
    marked_ordered_descriptor_iff_orbit W₀ (S₀) (l₀) (E.axis ∘ j)
      (CuspAdapted.simple E j) D I (fun i => w i)
  let e : {w // TightOrdered.Pattern hg D w} ≃ O := {
    toFun := fun w => ⟨fun i => w.val i, (hp w.val).mp w.property⟩
    invFun := fun v => ⟨fun i => v.val i, (hp (fun i => v.val i)).mpr v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f : O ≃ G ⧸ (referenceOrderedTupleStabilizer (M₀) (fun i => (E.axis (j i)).deck)) :=
    referenceOrderedTupleOrbitEquiv (M₀) (fun i => (E.axis (j i)).deck)
  rw [TightOrdered.count, TightAssignedParent.count,
    ← (f.symm.trans e.symm).tsum_eq]
  apply tsum_congr
  intro c
  have he : (f.symm c).val = c.out • (fun i => referenceWordClass (E.axis (j i)).deck) := by
    have hmk : (f.symm (QuotientGroup.mk (s := referenceOrderedTupleStabilizer (M₀)
        (fun i => (E.axis (j i)).deck)) c.out)).val =
        c.out • (fun i => referenceWordClass (E.axis (j i)).deck) := rfl
    have hc : QuotientGroup.mk (s := referenceOrderedTupleStabilizer (M₀)
        (fun i => (E.axis (j i)).deck)) c.out = c := Quotient.out_eq c
    rwa [hc] at hmk
  change TightOrdered.weight hg (f.symm c).val F q = _
  rw [he]
  exact representative hg Slices L K hA E C j c.out F q

end WP.V5.GenuineChildCut.TightExactSum

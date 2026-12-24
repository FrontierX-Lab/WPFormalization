import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutTransportUniqueness
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutOrientation

/-! Composition of original positively oriented cut transports and
actual based representatives of the original stabilizer classes. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.GenuineChildCut WP.V5.Local.BorderedSource WP.V5.Local.WPSource

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ)

local notation "V" => Vertex Γ cut

set_option maxHeartbeats 620000 in
-- The original composition expands the two incident-side transports.
/-- Positive original primitive conjugators compose with the actual
whole-deck composition, and so do the exact incident half-side lifts. -/
theorem original_oriented_cut_transport_compose
    (f g : MulAut (Deck Γ)) (δ η : Fin r → Deck Γ)
    (hδ : ∀ i, f (cut i).deck = δ i * (cut i).deck * (δ i)⁻¹)
    (hη : ∀ i, g (cut i).deck = η i * (cut i).deck * (η i)⁻¹)
    (E F : V ≃ V)
    (hE : ∀ (i : Fin r) (d : Deck Γ) (v : V),
      (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      E v = (f d * δ i * d⁻¹) • v)
    (hF : ∀ (i : Fin r) (d : Deck Γ) (v : V),
      (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      F v = (g d * η i * d⁻¹) • v) :
    let ζ := fun i => f (η i) * δ i
    (∀ i, (f * g) (cut i).deck = ζ i * (cut i).deck * (ζ i)⁻¹) ∧
    ∀ (i : Fin r) (d : Deck Γ) (v : V),
      (orderedLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v) →
      (F.trans E) v = ((f * g) d * ζ i * d⁻¹) • v := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro i
    rw [MulAut.mul_apply,hη,map_mul,map_mul,map_inv,hδ]
    group
  · intro i d v hv
    let k := g d * η i
    let a := k * d⁻¹
    have hEq : F v = a • v := hF i d v hv
    have hMove : moveWall Γ cut a (orderedLiftedWall Γ cut i d) =
        orderedLiftedWall Γ cut i k := by
      rw [moveWall_orderedLiftedWall]
      congr 1
      dsimp only [a]
      group
    have hL := moveWall_frontier Γ cut a (orderedLiftedWall Γ cut i d) hv
    change (moveWall Γ cut a (orderedLiftedWall Γ cut i d)).val ⊆
      frontier (componentRegion Γ cut (a • v)) at hL
    rw [hMove,← hEq] at hL
    change E (F v) = _
    rw [hE i k (F v) hL,hEq,← mul_smul]
    apply congrArg (fun x : Deck Γ => x • v)
    dsimp only [a,k]
    rw [MulAut.mul_apply,map_mul]
    group

set_option maxHeartbeats 620000 in
-- The original inner transport is checked on each incident lift.
/-- An inner original marking transports each lifted chamber by the same
literal deck element on both incident sides. -/
theorem original_oriented_cut_transport_inner (d : Deck Γ) :
    let f := MulAut.conj d
    (∀ i : Fin r, f (cut i).deck = d * (cut i).deck * d⁻¹) ∧
    ∀ (i : Fin r) (e : Deck Γ) (v : V),
      (orderedLiftedWall Γ cut i e).val ⊆ frontier (componentRegion Γ cut v) →
      (MulAction.toPerm d : V ≃ V) v = (f e * d * e⁻¹) • v := by
  refine ⟨fun _ => rfl,fun i e v _ => ?_⟩
  change d • v = (d * e * d⁻¹ * d * e⁻¹) • v
  apply congrArg (fun a : Deck Γ => a • v)
  group

set_option maxHeartbeats 620000 in
-- The original marking-class quotient is lifted with fixed primitive words.
/-- Every genuine oriented cut class has a full positive based
representative on the exact original ordered primitive words. -/
theorem exists_original_oriented_cut_based_representative
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (M : GeometricMarkingGroup P) (a : Fin r → PSLAxis R.val)
    (k : referenceOrderedOrientedStabilizer M a) :
    ∃ f : M.geometricAut, mappingClassOf P M f = k.val.val ∧
      ∀ i, ∃ d : Deck R.val, f.val (a i).deck = d * (a i).deck * d⁻¹ := by
  let _ : M.inner.Normal := M.inner_normal
  obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective k.val.val
  have hf' : mappingClassOf P M f = k.val.val := hf
  refine ⟨f,hf',fun i => ?_⟩
  have hK : k.val.val • ConjClasses.mk (a i).deck = ConjClasses.mk (a i).deck :=
    congrFun k.property i
  rw [← hf',markingClassOf_conjClass] at hK
  obtain ⟨d,hd⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hK.symm)
  exact ⟨d,hd.symm⟩

end WP.V5.Local.CutTree

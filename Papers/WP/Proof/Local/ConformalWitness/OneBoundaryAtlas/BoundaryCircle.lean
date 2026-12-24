import Papers.WP.Proof.Local.ConformalWitness.SpineComplement.ActualCollared
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCyclesConcrete

/-! Whole physical boundary and collar parametrization for the SAME actual
one-cycle regular neighborhood. No formal boundary subset is relabelled. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.OneBoundaryAtlas

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1

/-- One entire original boundary walk, with its genuine cyclic gluing. -/
def walkCircleHomeomorph {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X)
    (R : NetworkRotation N) (hcard : Nat.card (R.BoundaryCycle N) = 1) :
    AddCircle (1 : ℝ) ≃ₜ BoundaryWalkSpace N R := by
  let := (Nat.card_eq_one_iff_unique.mp hcard).1
  let c : R.BoundaryCycle N := Classical.choice (Nat.card_eq_one_iff_unique.mp hcard).2
  let F : BoundaryCycleSpace N R c ≃ₜ BoundaryWalkSpace N R :=
    { toFun := Subtype.val
      invFun q := ⟨q, Subsingleton.elim _ _⟩
      left_inv q := Subtype.ext rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact loopCircleHomeomorphAddCircle.symm.trans
    ((canonicalCycleCircleHomeomorph N R c).trans F)

/-- The entire actual physical frontier, with its subspace topology. -/
def boundaryCircleHomeomorph {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X)
    (D : NeighborhoodData N) (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1) :
    AddCircle (1 : ℝ) ≃ₜ {p : D.region | p.val ∈ frontier D.region} :=
  (walkCircleHomeomorph N D.rotation hcard).trans D.boundaryHomeo

/-- This is the SAME whole collar, reparametrized by its actual single circle. -/
def collarCircleHomeomorph {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X)
    (D : NeighborhoodData N) (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1)
    (hC : StrongTrace.SpineCollars D) :
    (AddCircle (1 : ℝ) × Ici (0 : ℝ)) ≃ₜ {p : D.region | p.val ∉ N.support} :=
  ((walkCircleHomeomorph N D.rotation hcard).prodCongr
    (Homeomorph.refl (Ici (0 : ℝ)))).trans hC.choose

theorem collarCircle_zero {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X)
    (D : NeighborhoodData N) (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1)
    (hC : StrongTrace.SpineCollars D) (q : AddCircle (1 : ℝ)) :
    (collarCircleHomeomorph N D hcard hC (q, ⟨0, by simp⟩)).val =
      (boundaryCircleHomeomorph N D hcard q).val :=
  hC.choose_spec (walkCircleHomeomorph N D.rotation hcard q)

/-- The full collar's normal coordinate is zero EXACTLY on the original
ambient frontier. Injectivity and the actual zero section supply the converse. -/
theorem collarCircle_frontier_iff {X : Type} [MetricSpace X]
    (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N)
    (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1) (hC : StrongTrace.SpineCollars D)
    (p : AddCircle (1 : ℝ) × Ici (0 : ℝ)) :
    (collarCircleHomeomorph N D hcard hC p).val.val ∈ frontier D.region ↔ p.2.val = 0 := by
  let E := collarCircleHomeomorph N D hcard hC
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := (boundaryCircleHomeomorph N D hcard).surjective ⟨(E p).val, hp⟩
    have he : E (q, ⟨0, by simp⟩) = E p := by
      apply Subtype.ext
      exact (collarCircle_zero N D hcard hC q).trans (congrArg Subtype.val hq)
    have ht := congrArg (fun x : AddCircle (1 : ℝ) × Ici (0 : ℝ) => x.2.val) (E.injective he)
    exact ht.symm
  · intro hp
    have ht : p.2 = ⟨0, by simp⟩ := Subtype.ext hp
    change (collarCircleHomeomorph N D hcard hC (p.1, p.2)).val.val ∈ frontier D.region
    rw [ht]
    rw [congrArg Subtype.val (collarCircle_zero N D hcard hC p.1)]
    exact (boundaryCircleHomeomorph N D hcard p.1).property

end WP.V5.Local.ConformalWitness.OneBoundaryAtlas

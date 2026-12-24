import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopIso
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodeData
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularConductorLocus

/-! Finiteness of the automorphism group reduces to preserving the distinguished node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

theorem finite_partition {I : Type*} {J : Type*} [Finite J] (w : I → J)
    (h : ∀ u : I, Finite {v : I // w v = w u}) : Finite I := by
  have hd (j : J) : Finite {v : I // w v = j} := by
    by_cases hj : ∃ i, w i = j
    · obtain ⟨i,rfl⟩ := hj
      exact h i
    let _ : IsEmpty {v : I // w v = j} := ⟨fun v => hj ⟨_,v.property⟩⟩
    infer_instance
  exact Finite.of_injective (fun i : I => (⟨w i,i,rfl⟩ : Σ j, {v : I // w v = j}))
    (fun _ _ he => congrArg (fun t => t.2.val) he)

theorem singular [LocallyOfFiniteType q] : ¬ SmoothAt P.d P.origin := by
  let _ := P.finite_type
  obtain ⟨N⟩ := P.node
  let _ := N.curveEtale
  let _ := N.nodeEtale
  rw [← N.curve_point]
  exact (actualEtaleSplitNodeChart_not_smoothAt_iff P.d N.toCurve N.toNode
    N.ground_square N.point).mpr N.origin_point

abbrev stabilizer (t : Fin n → (pt K ⟶ P.Y)) :=
  {u : MarkedFamilyIso P.d P.d t t // u.iso.hom P.origin = P.origin}

theorem finite_of_stabilizer (H : PrestableFieldFibre q g) (t : Fin n → (pt K ⟶ P.Y))
    (hs : Finite (P.stabilizer t)) : Finite (MarkedFamilyIso P.d P.d t t) := by
  let _ := H.proper
  let _ := P.proper
  let _ := LocallyOfFiniteType.isLocallyNoetherian P.d
  let _ := QuasiCompact.compactSpace_of_compactSpace P.d
  let _ : IsNoetherian P.Y := ⟨⟩
  let _ := PencilGrad.nodes_finite _ (P.nodal H.nodal)
  let A := MarkedFamilyIso P.d P.d t t
  have hx (u : A) : u.iso.hom P.origin ∉ actualSmoothLineLocus P.d := by
    rw [actualSmoothLineLocus_mem_iff]
    intro hu
    have hy := actualSmoothAt_etaleLift P.d u.iso.hom hu
    rw [u.hom_over] at hy
    exact P.singular hy
  let w (u : A) : PencilGrad.Nodes P.d := ⟨_,hx u⟩
  apply finite_partition w
  intro u
  let T := {v : A // w v = w u}
  have hn (v : T) : (v.val.trans u.symm).iso.hom P.origin = P.origin := by
    have he : v.val.iso.hom P.origin = u.iso.hom P.origin := congrArg Subtype.val v.property
    change (v.val.iso.hom ≫ u.iso.inv) P.origin = P.origin
    rw [Scheme.Hom.comp_apply,he,← Scheme.Hom.comp_apply,u.iso.hom_inv_id]
    rfl
  refine Finite.of_injective (fun v : T => (⟨_,hn v⟩ : P.stabilizer t)) ?_
  intro v v' hv
  apply Subtype.ext
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  exact (cancel_mono u.iso.inv).mp
    (congrArg (fun i : P.stabilizer t => i.val.iso.hom) hv)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

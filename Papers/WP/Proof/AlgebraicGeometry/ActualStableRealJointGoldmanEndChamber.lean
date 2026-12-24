import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndPolygon

/-! The actual end list of a chamber, including its full abelian boundary relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.Axial
open scoped Pointwise
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

variable {n k : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {a : PSLAxis R.val} {c : CutComponent a} (C : SingleChamber P a c k)

local notation "K" => componentStabilizer a c
local notation "Y" i:max => SingleChamber.f C (PeripheralSystem.generator (SingleChamber.Q C) i)
local notation "b" => SingleChamber.j C

theorem SingleChamber.forward (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (i : Fin k) (hi : i ≠ b) :
    ForwardEnd P (Y i).val := by
  refine (forward_or_negative hP (C.periph i hi)).resolve_right ?_
  obtain ⟨F,hF,he⟩ := C.ρ.property.marking
  rw [← C.proj]
  exact no_negative_image C.Q F hF C.ρ.val.hom he (C.Q.generator i) (C.pos i)

theorem SingleChamber.list (hP : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (d : K) (hd : IsConj (Y b) d) :
    ∃ L : List (K), L.length = k - 1 ∧ (∀ i ∈ L, ForwardEnd P i.val) ∧
      Abelianization.of (L.prod * d) = 1 := by
  let U := Finset.univ.erase b
  let v (i : Fin k) := C.f (C.Q.generator i)
  let L := U.toList.map v
  refine ⟨L,?_,?_,?_⟩
  · simp [L,U,Finset.card_erase_of_mem]
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    exact C.forward hP u (Finset.mem_erase.mp (Finset.mem_toList.mp hu)).1
  have H := congrArg (Abelianization.lift (Abelianization.of.comp C.f.toMonoidHom))
    (peripheral_product C.Q C.hk C.pos)
  simp only [map_prod,Abelianization.lift_apply_of,MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom,map_one] at H
  rw [map_mul,← map_conjugate_ends Abelianization.of hd,mul_comm,
    map_list_prod,List.map_map,Finset.prod_map_toList]
  exact (Finset.mul_prod_erase _ (fun i => Abelianization.of (v i))
    (Finset.mem_univ b)).trans H

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

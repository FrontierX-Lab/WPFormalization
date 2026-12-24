import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopAction

/-! The local factor one half counts choices of branch order, also at a symmetric node. -/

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
variable {C D E : StableMarkedCurveFamily (pt K) g (n + 2)}
variable (P : Pair C) (Q : Pair D) (R : Pair E)
variable [IsAlgClosed K]
local notation "X₀" => C.prestable.curve
local notation "a₀" => C.prestable.marks 0 o
local notation "b₀" => C.prestable.marks 1 o

theorem finite_source (C : StableMarkedCurveFamily (pt K) g n) : Finite (C ⟶ C) := by
  let u := cartesianStableFamilyIdentity.app C
  exact u.inv.automorphismEquiv.finite_iff.mpr (C.stable K (𝟙 _))

def toOrdered : (C ⟶ C) ≃ {v : Fix P // ordered P P v.val} :=
  (ordered_equiv P P).trans {
    toFun := fun v => ⟨⟨v.val,v.property.1⟩,v.property⟩
    invFun := fun v => ⟨v.val.val,v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def exchangeable : Prop := ∃ v : Fix P, ¬ ordered P P v.val

theorem fix_count_exchange (h : exchangeable P) :
    Nat.card (Fix P) = 2 * Nat.card (C ⟶ C) := by
  classical
  let _ := finite_source C
  obtain ⟨u,hu⟩ := h
  let f : {v : Fix P // ¬ ordered P P v.val} ≃ {v : Fix P // ordered P P v.val} :=
    (translate P u).subtypeEquiv (fun v => (toggle P u hu v).symm)
  let e := (Equiv.sumCongr (toOrdered P) ((toOrdered P).trans f.symm)).trans
    (Equiv.sumCompl (fun v : Fix P => ordered P P v.val))
  rw [Nat.card_congr e.symm,Nat.card_sum,two_mul]

theorem fix_count_distinct (h : ¬ exchangeable P) :
    Nat.card (Fix P) = Nat.card (C ⟶ C) := by
  let f : Fix P ≃ {v : Fix P // ordered P P v.val} := {
    toFun := fun v => ⟨v,Classical.byContradiction fun hv => h ⟨v,hv⟩⟩
    invFun := Subtype.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr (f.trans (toOrdered P).symm)

open scoped Classical in
def orderCount : ℕ := if exchangeable P then 1 else 2

theorem half_weight :
    (Nat.card (Fix P) : ℝ)⁻¹ = (orderCount P : ℝ) * (Nat.card (C ⟶ C) : ℝ)⁻¹ / 2 := by
  classical
  unfold orderCount
  split
  · rename_i h
    rw [fix_count_exchange P h,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_inv_rev]
    ring
  rename_i h
  rw [fix_count_distinct P h,Nat.cast_ofNat]
  ring

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

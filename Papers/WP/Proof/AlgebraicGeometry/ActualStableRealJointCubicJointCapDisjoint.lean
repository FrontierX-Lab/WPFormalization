import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapTail

/-! The pulled-back wrong-label collision is disjoint from the first collision. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

def swapFresh (n : ℕ) : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (Fin.succ 0)

theorem swap_together {D C : StableMarkedCurveFamily K g (n + 2)}
    (e : D ⟶ relabelStableFamily C (swapFresh n)) {t : Fin n}
    (h : together D t.succ.succ 0) : together C t.succ.succ (Fin.succ 0) := by
  refine together_map (G := C) e.iso.hom ?_ ?_ h
  · have he := e.marks t.succ.succ
    change _ = C.prestable.marks (swapFresh n t.succ.succ) at he
    have ha : swapFresh n t.succ.succ = t.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
    exact he.trans (congrArg C.prestable.marks ha)
  have he := e.marks 0
  change _ = C.prestable.marks (swapFresh n 0) at he
  simpa [swapFresh] using he

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

theorem first_collision {i : J₂} {x : V₂} (hx : x ∈ (Y₂).chart i) {t : Fin n}
    (hz : (sectionAt h₁ t.succ).coord i x = 0) :
    together ((Q₂).curve i (c₂ x)) t.succ.succ 0 :=
  collision_together ((F).zero_collides h₁ i t.succ hx hz)

theorem second_image {i : J₂} {x : V₂} (hx : x ∈ (Y₂).chart i) {t : Fin n}
    (hz : together ((Q₂).curve i (c₂ x)) t.succ.succ (Fin.succ 0)) :
    together ((domains h₁).curve ((F).onIndex i) (c₁ ((F).chartMap i x))) t.succ 0 := by
  rw [Projection.chartMap,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  exact together_forget (F) hx hz

theorem transferred_disjoint {i j : J₂} {x y : V₂} (hx : x ∈ (Y₂).chart i)
    (hy : y ∈ (Y₂).chart j) {t u : Fin n} (htu : t ≠ u)
    (hz : (sectionAt h₁ t.succ).coord i x = 0)
    (e : (Q₂).curve i (c₂ x) ⟶ relabelStableFamily ((Q₂).curve j (c₂ y)) (swapFresh n))
    {l : J₁} {z : V₁} (hv : z ∈ (Y₁).chart l)
    (b : (domains h₁).curve ((F).onIndex j) (c₁ ((F).chartMap j y)) ⟶
      (Q₁).curve l (c₁ z)) :
    (sectionAt hr u).coord l z ≠ 0 := by
  intro hc
  have hi := second_image hr hy (swap_together e (first_collision hr hx hz))
  exact collision_excludes ((Drop.forget hr).zero_collides hr l u hv hc) htu
    (together_map b.iso.hom (b.marks t.succ) (b.marks 0) hi)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

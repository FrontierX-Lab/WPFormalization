import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickCollapse

/-! Choose a marking whose contraction does not meet a given regular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback



open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open Fibre
local notation "o" => IsLocalRing.closedPoint ℂ


variable (A : Family 0 (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (h : 2 < 2 * 0 + n) (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)

local notation "X" => cartesianStableFamily A.family x
abbrev ordered (σ : Equiv.Perm (Fin (n + 1))) : Family 0 (n + 1) :=
  ⟨A.base,A.noetherian,A.ground,relabelStableFamily A.family σ⟩

local notation "D" σ:max => drop h (ordered A σ)
local notation "H" σ:max => cartesianStableFamily (Drop.old (D σ)) x

def successor (σ : Equiv.Perm (Fin (n + 1))) : Lift h (H σ) :=
  ⟨ordered A σ,inferInstance,inferInstance,x,hx,𝟙 _⟩

variable (u : Point (cartesianStableFamily A.family x).prestable.curve)
    (hu : SmoothAt (cartesianStableFamily A.family x).prestable.projection (u o))
    (ha : ∀ j, u ≠ (cartesianStableFamily A.family x).prestable.marks j)

include hu ha hx in
theorem select_off :
    ∃ σ : Equiv.Perm (Fin (n + 1)), u ≫ (successor A h x hx σ).contract ≠
      (successor A h x hx σ).point := by
  by_contra! he
  have hi (i : Fin (n + 1)) : (X).prestable.marks i o ∈ irreducibleComponent (u o) := by
    let σ := Equiv.swap (0 : Fin (n + 1)) i
    have hm : (X).prestable.marks (σ 0) o ∈ irreducibleComponent (u o) :=
      shares_mark (successor A h x hx σ) u hu (he σ)
    rwa [show σ 0 = i from Equiv.swap_apply_left _ _] at hm
  exact collapsed_not_all (successor A h x hx 1) u hu (by omega) (ha 0) (he 1) hi

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

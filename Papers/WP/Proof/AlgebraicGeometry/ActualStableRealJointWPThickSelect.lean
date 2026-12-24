import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickComponent

/-! Projection of a smooth point onto a three-pointed component. -/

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


variable (A : Family 0 4) [IsAffine A.base] [IsReduced A.base]
  (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)

local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)

abbrev permuted (σ : Equiv.Perm (Fin 4)) : Family 0 (3 + 1) :=
  ⟨A.base,A.noetherian,A.ground,relabelStableFamily A.family σ⟩

local notation "X" => cartesianStableFamily A.family x
local notation "D" σ:max => drop h₃ (permuted A σ)
local notation "H" σ:max => cartesianStableFamily (Drop.old (D σ)) x

def projected (σ : Equiv.Perm (Fin 4)) (hx : x ≫ A.ground = 𝟙 _) :
    Lift h₃ (H σ) :=
  ⟨permuted A σ,inferInstance,inferInstance,x,hx,𝟙 _⟩

variable (u : Point (cartesianStableFamily A.family x).prestable.curve)
    (hu : SmoothAt (cartesianStableFamily A.family x).prestable.projection (u o))
    (ha : ∀ j, u ≠ (cartesianStableFamily A.family x).prestable.marks j)

include hu ha in
theorem choose_three :
    ∃ σ : Equiv.Perm (Fin 4), u ≫ (projected A x σ hx).contract ≠
      (projected A x σ hx).point := by
  by_contra! he
  have hi (i : Fin 4) : (X).prestable.marks i o ∈ irreducibleComponent (u o) := by
    let σ := Equiv.swap (0 : Fin 4) i
    have hm : (X).prestable.marks (σ 0) o ∈ irreducibleComponent (u o) :=
      shares_mark (projected A x σ hx) u hu (he σ)
    rwa [show σ 0 = i from Equiv.swap_apply_left _ _] at hm
  let σ : Equiv.Perm (Fin 4) := 1
  let B := projected A x σ hx
  by_cases hv : ∃ t, B.point = (H σ).prestable.marks t
  · obtain ⟨t,ht⟩ := hv
    obtain ⟨I,_⟩ := B.collision t ht
    obtain ⟨s,hs⟩ := exists_ne t
    have hr := I.terminal (irreducibleComponent (u o))
      isIrreducible_irreducibleComponent.2 (hi t.succ) s.succ (hi s.succ)
    exact hs (Fin.succ_injective _ (hr.resolve_left (Fin.succ_ne_zero _)))
  push Not at hv
  let _ : Smooth (H σ).prestable.projection := actualStableTrinionFamily_smooth (𝟙 k) _
  let _ := B.unchanged hv
  exact ha 0 ((cancel_mono B.contract).mp (he σ))

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

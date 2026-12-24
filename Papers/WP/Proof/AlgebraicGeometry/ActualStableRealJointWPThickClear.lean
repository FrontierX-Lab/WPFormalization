import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSelect

/-! Separation of the fourth point after contraction. -/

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

local notation "X" => cartesianStableFamily A.family x
local notation "D" σ:max => drop h₃ (permuted A σ)
local notation "H" σ:max => cartesianStableFamily (Drop.old (D σ)) x

variable (u : Point (cartesianStableFamily A.family x).prestable.curve)
    (hu : SmoothAt (cartesianStableFamily A.family x).prestable.projection (u o))
    (ha : ∀ j, u ≠ (cartesianStableFamily A.family x).prestable.marks j)

include hu ha hx in
theorem projected_clear :
    ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4,
      u ≫ (projected A x σ hx).contract ≠
        (cartesianStableFamily A.family x).prestable.marks j ≫ (projected A x σ hx).contract := by
  obtain ⟨σ,hσ⟩ := choose_three A x hx u hu ha
  let B := projected A x σ hx
  let _ := (H σ).prestable.proper
  refine ⟨σ,?_⟩
  intro j h
  apply ha j
  apply B.away u ((cartesianStableFamily A.family x).prestable.marks j) h
  have hu' : (u ≫ B.contract) ≫ (H σ).prestable.projection = 𝟙 _ := by
    change u ≫ B.contract = (X).prestable.marks j ≫ B.contract at h
    rw [h]
    rw [Category.assoc,B.over_base]
    exact (X).prestable.section_eq j
  intro w
  exact avoid_mark (H σ).prestable.projection B.point _ B.section_eq hu' (𝟙 k)
    (by simpa using Ne.symm hσ) w

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

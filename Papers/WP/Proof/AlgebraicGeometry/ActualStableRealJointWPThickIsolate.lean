import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickOff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSelection

/-! Each step preserves a regular unmarked point with singleton fibre. -/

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
local notation "D" σ:max => drop h (ordered A σ)
local notation "H" σ:max => cartesianStableFamily (Drop.old (D σ)) x

variable (u : Point (cartesianStableFamily A.family x).prestable.curve)
    (hu : SmoothAt (cartesianStableFamily A.family x).prestable.projection (u o))
    (ha : ∀ j, u ≠ (cartesianStableFamily A.family x).prestable.marks j)

variable (hp : u ≫ (cartesianStableFamily A.family x).prestable.projection = 𝟙 _)

include hu ha hx hp h in
theorem isolate_step :
    ∃ (F : StableMarkedCurveFamily A.base 0 n) (w : Fin n ↪ Fin (n + 1))
      (c : A.family.prestable.curve ⟶ F.prestable.curve)
      (hc : c ≫ F.prestable.projection = A.family.prestable.projection),
      let Y := cartesianStableFamily F x
      let p := fibreMap x c hc
      (∀ j, A.family.prestable.marks (w j) ≫ c = F.prestable.marks j) ∧
      SmoothAt Y.prestable.projection ((u ≫ p) o) ∧
      (∀ j, u ≫ p ≠ Y.prestable.marks j) ∧
      (∀ z, u ≫ p = z ≫ p → u = z) ∧
      ∀ y : Point A.base, Smooth (cartesianStableFamily A.family y).prestable.projection →
        IsIso (fibreMap y c hc) := by
  dsimp only
  obtain ⟨σ,he⟩ := select_off A h x hx u hu ha
  let B := successor A h x hx σ
  let w := (Fin.succEmb n).trans σ.toEmbedding
  have hi : B.contract = fibreMap x (D σ).c (D σ).over_base := by
    change (_ ≫ 𝟙 _) = _
    exact Category.comp_id _
  have hh (z : Point (X).prestable.curve) (hz : u ≫ B.contract = z ≫ B.contract) :
      u = z := B.away _ _ hz (off_centre B u hp he)
  refine ⟨(D σ).old,w,(D σ).c,(D σ).over_base,(D σ).marks,?_,?_,?_,?_⟩
  · erw [← hi]
    exact off_regular B u hu hp he
  · intro j hj
    erw [← hi,← B.marks] at hj
    exact ha (w j) (hh _ hj)
  · intro z hz
    erw [← hi] at hz
    exact hh z hz
  exact fun y hy => keep_iso (ordered A σ) h (D σ) y hy

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

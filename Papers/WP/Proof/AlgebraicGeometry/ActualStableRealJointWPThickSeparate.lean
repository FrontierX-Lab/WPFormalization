import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickIterate

/-! Separate the specified point from every original mark under a trinion contraction. -/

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


variable (A : Family 0 n) [IsAffine A.base] [IsReduced A.base]
    (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)
local notation "X" => cartesianStableFamily A.family x
local notation "m" => A.family.prestable.marks
local notation "f" => A.family.prestable.projection

variable (u : Point (cartesianStableFamily A.family x).prestable.curve)
    (hu : SmoothAt (cartesianStableFamily A.family x).prestable.projection (u o))
    (ha : ∀ j, u ≠ (cartesianStableFamily A.family x).prestable.marks j)

variable (hp : u ≫ (cartesianStableFamily A.family x).prestable.projection = 𝟙 _)

variable (C : StableMarkedCurveFamily k 0 3)

include hu ha hx hp in
theorem separate_marks (h : 2 < 2 * 0 + n) :
    ∃ (w : Fin 3 ↪ Fin n) (q : A.family.prestable.curve ⟶ C.prestable.curve),
      q ≫ C.prestable.projection = f ≫ A.ground ∧
      (∀ i, (m) (w i) ≫ q = A.ground ≫ C.prestable.marks i) ∧
      (∀ j, u ≫ pullback.fst (f) x ≫ q ≠ x ≫ (m) j ≫ q) ∧
      ∀ y : Point A.base, y ≫ A.ground = 𝟙 _ →
        Smooth (cartesianStableFamily A.family y).prestable.projection →
        IsIso (pullback.fst (f) y ≫ q) := by
  obtain ⟨w,q,hq,hm,hi,hf⟩ := isolate_all A x hx u hu ha hp C (by omega)
  refine ⟨w,q,hq,hm,?_,hf⟩
  intro j he
  apply ha j
  apply hi
  have hb : (X).prestable.marks j ≫ pullback.fst (f) x = x ≫ (m) j :=
    cartesianMarks_fst _ _ _ A.family.prestable.section_eq j
  rw [← Category.assoc ((X).prestable.marks j),hb,Category.assoc]
  exact he

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

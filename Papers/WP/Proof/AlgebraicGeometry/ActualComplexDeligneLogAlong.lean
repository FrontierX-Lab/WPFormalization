import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLiftIso
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneToFibre

/-! A logarithmic reading is unchanged after transport of the two powers and the metric. -/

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

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction


open Deligne.Split.Vanishing ArbitraryLogarithmic

local notation "P" => Scheme.Modules.pullback
local notation "α₀" => Scheme.ΓSpecIso (CommRingCat.of ℂ)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "I" C => actualStableMarkedLogarithmicTwist_inclusion C (K C)

variable {R : Type} [CommRing R] {C : StableMarkedCurveFamily (aff R) g n}
    {D : StableMarkedCurveFamily k g n}
    (f : D.prestable.curve ⟶ C.prestable.curve) (a : (P f).obj (K C) ≅ K D)
    (b : (P f).obj (L C) ≅ L D) {y : k ⟶ D.prestable.curve}
    {i : Fin (A C).size} {j : Fin (A D).size}
    {E : (P (y ≫ f)).obj (L C) ≅ unit k} {B : (P y).obj (L D) ≅ unit k}

open System.FrameGauge Deligne

theorem logValue_along (q : PowerPair C) (q' : PowerPair D)
    (hi : inFrame C (y ≫ f) i) (hj : inFrame D y j)
    (h₁ : actualRankOneSectionRing_pullbackToFrames (charts C) (A C).frame f b
      (A C).covers (charts D) (A D).frame (A D).covers q.cubic.val = q'.cubic.val)
    (h₂ : actualRankOneSectionRing_pullbackToFrames (charts C) (A C).frame f b
      (A C).covers (charts D) (A D).frame (A D).covers q.quad.val = q'.quad.val)
    {w u : ℝ} (h : w = u * Complex.normSq (lineUnit f b hi hj : ℂ)) :
    logValue q i (y ≫ f) w = logValue q' j y u := by
  let c : ℂ := lineUnit f b hi hj
  have hc : c ≠ 0 := (lineUnit f b hi hj).ne_zero
  have he (x z : ℂ) : c ^ 3 * x / (c ^ 2 * z) = c * (x / z) := by
    rw [show c ^ 3 = c ^ 2 * c from pow_succ _ _,mul_assoc,
      mul_div_mul_left _ _ (pow_ne_zero _ hc),mul_div_assoc]
  rw [logValue,logValue,reading_along f b hi hj _ _ h₁,reading_along f b hi hj _ _ h₂]
  dsimp only [c] at hc he
  simp only [mul_eq_zero_iff_left (pow_ne_zero 3 hc),mul_eq_zero_iff_left (pow_ne_zero 2 hc),
    he,map_mul,h,mul_assoc]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

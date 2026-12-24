import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneImageFactor

/-! Evaluation of the transition unit in an actual pair of logarithmic frames. -/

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

theorem lineUnit_scalar (hi : inFrame C (y ≫ f) i) (hj : inFrame D y j)
    (hE : Omega.Reads ((A C).frame i) (y ≫ f) E)
    (hB : Omega.Reads ((A D).frame j) y B) :
    (α₀).hom (unitCoefficient (E.inv ≫ (Scheme.Modules.pullbackComp y f).inv.app (L C) ≫
      (P y).map b.hom ≫ B.hom)) = (lineUnit f b hi hj : ℂ) := by
  let U := f ⁻¹ᵁ charts C i ⊓ charts D j
  have hu : ⊤ ≤ y ⁻¹ᵁ U := fun _ h => ⟨hi h,hj h⟩
  rw [Omega.image_coefficient f b (charts C) (A C).frame (A C).covers (charts D)
    (A D).frame hE hB hu inf_le_left inf_le_right]
  rfl

theorem lineUnit_factor (hi : inFrame C (y ≫ f) i) (hj : inFrame D y j)
    (hE : Omega.Reads ((A C).frame i) (y ≫ f) E)
    (hB : Omega.Reads ((A D).frame j) y B)
    (h : (P f).map (I C) ≫ b.hom = a.hom ≫ I D)
    [IsIso ((P (y ≫ f)).map (I C))] [IsIso ((P y).map (I D))]
    (d : (P y).obj (K D) ⟶ unit k) :
    (lineUnit f b hi hj : ℂ) *
      (α₀).hom (unitCoefficient ((asIso ((P y).map (I D)) ≪≫ B).inv ≫ d)) =
    (α₀).hom (unitCoefficient ((asIso ((P (y ≫ f)).map (I C)) ≪≫ E).inv ≫
      (Scheme.Modules.pullbackComp y f).inv.app (K C) ≫ (P y).map a.hom ≫ d)) := by
  rw [← lineUnit_scalar f b hi hj hE hB]
  exact Omega.coefficient_factor f a b (I C) (I D) y E B h d

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

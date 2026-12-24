import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIntrinsicRetarget

/-! Lifts at corresponding points determine the marked isomorphism upstairs. -/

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

variable {hr : 2 < 2 * g + n} {C D : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] [Smooth D.prestable.projection] (a : D ⟶ C)
    (B : Lift hr C) (W : Lift hr D)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (l : unit W.A.base ≅ markedCotangent W.A.family 0)

local notation "M₀" => actualStableCanonicalModuleLine_familyIso_arbitraryBase
    (F := C) (H := D) a
local notation "t" => Lift.point W ≫ Iso.hom (MarkedFamilyIso.iso a)

omit [Smooth D.prestable.projection] in
theorem lift_over (he : B.point = t) :
    ∃ b : B.source ⟶ W.source, b.iso.hom ≫ W.contract ≫ a.iso.hom = B.contract := by
  let U : Lift hr C := { W with toOld := W.toOld ≫ a }
  have hp : U.point = t := by
    change W.source.prestable.marks 0 ≫ W.c ≫ W.toOld.iso.hom ≫ a.iso.hom = _
    rw [← Category.assoc W.c,← Category.assoc]
    rfl
  obtain ⟨b,hb,_⟩ := B.unique U (he.trans hp.symm)
  refine ⟨b,?_⟩
  rw [show W.contract ≫ a.iso.hom = U.contract from Category.assoc _ _ _]
  exact hb

theorem derivative_intrinsic :
    derivative B s = intrinsic B.point B.section_eq B.contract rfl ≫
      (Deligne.pulledFrame B.A.family B.x 0 s).inv := by
  rw [← cancel_mono (Deligne.pulledFrame B.A.family B.x 0 s).hom,relative_formula,
    Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFibreRead

/-! The fresh cotangent scalar transforms by the actual marked arrow upstairs. -/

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

theorem FibreRead.transport {i : Fin (A C).size} {j : Fin (A D).size}
    (ht : B.point = t)
    (hi : inFrame C (t) i) (hj : inFrame D W.point j)
    {v w : ℂ} (hv : FibreRead B s i v) (hw : FibreRead W l j w) :
    ∃ b : B.source ⟶ W.source,
      (α₀).hom (markedCotangentTransition b 0 s l).val * v =
      (lineUnit (G := C) (H := D) a.iso.hom
        (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := C) (H := D) a)
        hi hj : ℂ) * w := by
  obtain ⟨b,hb⟩ := lift_over a B W ht
  have ht' : (t) ≫ C.prestable.projection = 𝟙 _ := ht ▸ B.section_eq
  obtain ⟨h₁,E,hE,rfl⟩ := hv.recenter B s (t) ht' ht
  obtain ⟨h₂,R,hR,rfl⟩ := hw
  have ho : W.source.prestable.marks 0 ≫ W.contract ≫ a.iso.hom = t :=
    (Category.assoc _ _ _).symm
  let f := actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := C) (H := D) a
  have hu := actualMarkedLogarithmicInclusion_familyIso (F := C) (H := D) a
  refine ⟨b,?_⟩
  rw [← Deligne.pulledFrame_span B.A.family W.A.family B.x W.x 0 s l b,
    lineUnit_factor a.iso.hom (M₀) f hi hj hE hR hu,mul_comm,← map_mul (α₀).hom.hom]
  apply congrArg (α₀).hom
  let x := Deligne.pulledFrame B.A.family B.x 0 s
  let y := Deligne.pulledFrame W.A.family W.x 0 l
  let r := intrinsic (t) ht' B.contract ht
  let e := stableMarkedCotangent_iso b 0
  let m := asIso ((P (t)).map (I C)) ≪≫ E
  change unitCoefficient (m.inv ≫ r ≫ x.inv) * unitCoefficient (x.hom ≫ e.hom ≫ y.inv) =
    unitCoefficient (m.inv ≫ _)
  rw [← unitCoefficient_comp,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    ← Category.assoc r,show r ≫ e.hom = _ from
      intrinsic_iso (t) ht' B.contract ht (W.contract ≫ a.iso.hom) ho b hb,
    intrinsic_retarget a W.point W.section_eq ht' W.contract rfl,derivative_intrinsic]
  simp only [Category.assoc]
  rfl

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshIntrinsic

/-! The scalar of the fresh differential transforms by the actual cotangent cocycle. -/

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

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase


variable {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (B : Lift hr C)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)

variable (D : Lift hr C) (l : unit D.A.base ≅ markedCotangent D.A.family 0)
    (r : C.prestable.curve)

theorem transport_number (a : B.source ⟶ D.source)
    (ha : a.iso.hom ≫ D.contract = B.contract)
    (h : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen)
    (h' : ⊤ ≤ D.point ⁻¹ᵁ ((atlas C) r).originalOpen) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (markedCotangentTransition a 0 s l).val *
      number B s r h = number D l r h' := by
  let _ := separated C
  have ht : B.point = D.point := by
    rw [Lift.point,← ha,← Category.assoc,a.marks]
    rfl
  rw [number_formula D.point D.section_eq B s r h ht h',
    number_formula D.point D.section_eq D l r h' rfl h',
    ← Deligne.pulledFrame_span B.A.family D.A.family B.x D.x 0 s l a,mul_comm,
    ← map_mul (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom]
  apply congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  let x := Deligne.pulledFrame B.A.family B.x 0 s
  let y := Deligne.pulledFrame D.A.family D.x 0 l
  let u := intrinsic D.point D.section_eq B.contract ht
  let v := intrinsic D.point D.section_eq D.contract rfl
  let w := Omega.frame (atlas C) r D.point h'
  let e := stableMarkedCotangent_iso a 0
  change unitCoefficient (w.inv ≫ u ≫ x.inv) * unitCoefficient (x.hom ≫ e.hom ≫ y.inv) =
    unitCoefficient (w.inv ≫ v ≫ y.inv)
  rw [← unitCoefficient_comp,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    ← Category.assoc u,show u ≫ e.hom = v from
      intrinsic_iso D.point D.section_eq B.contract ht D.contract rfl a ha]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

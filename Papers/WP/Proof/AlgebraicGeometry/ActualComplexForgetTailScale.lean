import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetScaleTest

/-! The affine tail coordinate scales by the moving section displacement on the whole family. -/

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

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

attribute [local instance] PointedPrestableFamily.proper

variable {R : Type} [CommRing R] [Algebra ℂ R]
    {E : StableMarkedCurveFamily (aff R) g n} {t : Fin n}
    {a : aff R ⟶ E.prestable.curve} (L : Collision E t a)

abbrev patch := BaseChange.polynomialChart ℂ R (parameter L.d) true

abbrev tail := pullback (L.F.toConic L.d) (patch L)

abbrev source : tail L ⟶ L.F.src := pullback.fst (L.F.toConic L.d) (patch L) ≫
    L.F.projection L.d

theorem source_inc :
    source L ≫ L.F.inc = L.F.tail L.d L.D ≫ L.D.down := by
  rw [source,Category.assoc,EtaleAxis.tail,Category.assoc,EtaleAxis.down_inside]

theorem source_coord :
    source L ≫ L.F.coord = L.F.tailCoord L.d ≫ scaleMap L.d := by
  let i := RelativeP1.polynomialChart ℂ R (parameter L.d) false
  have h : patch L ≫ AxisChart.contract L.d = scaleMap L.d ≫ i :=
    ConicContraction.polynomial_morphism ℂ R (parameter L.d) false true
  apply (cancel_mono i).mp
  rw [source,Category.assoc,Category.assoc,Category.assoc,← h]
  change pullback.fst (L.F.toConic L.d) (patch L) ≫
      pullback.fst (L.F.mapped L.d) (AxisChart.contract L.d) ≫ L.F.mapped L.d =
    pullback.snd (L.F.toConic L.d) (patch L) ≫ patch L ≫ AxisChart.contract L.d
  rw [pullback.condition,← Category.assoc,← Category.assoc,pullback.condition]

theorem zero_source (z : aff R ⟶ tail L)
    (hz : z ≫ L.F.tailCoord L.d = value (0 : R)) :
    z ≫ source L = L.F.lift := by
  apply L.F.unique_zero
  rw [Category.assoc,source_coord,← Category.assoc,hz,scale_zero,Category.id_comp]

theorem coincide_of_value {T : Scheme.{0}} (x : T ⟶ aff R)
    (hx : x ≫ value L.d = x ≫ value (0 : R)) : x ≫ a = x ≫ E.prestable.marks t := by
  obtain ⟨z,hz,hz'⟩ := L.one
  have he : (x ≫ z ≫ source L) ≫ L.F.coord = x ≫ value (0 : R) := by
    rw [Category.assoc,Category.assoc,source_coord,← Category.assoc z,hz',scaleMap,
      AxisChart.scale,mul_one,hx]
  let v := L.F.cart.lift _ _ he
  have hv : v ≫ L.F.lift = x ≫ z ≫ source L := L.F.cart.lift_fst _ _ _
  have hw : v = x := (Category.comp_id v).symm.trans (L.F.cart.lift_snd _ _ _)
  rw [hw] at hv
  rw [← L.last,← hz,Category.assoc,← source_inc,← Category.assoc z,
    ← Category.assoc,← hv,Category.assoc,L.F.fac]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

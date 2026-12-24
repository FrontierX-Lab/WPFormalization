import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedSelfComparison

/-! Each test family has an open and closed locus with a unique projective parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis



local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S Z : Scheme.{0}} {p : S ⟶ ground} {F : StableMarkedCurveFamily S 0 4}
    {Y : Over (pullback p axis)}
    (e : (actualStableChartComparison p axis F model).obj.RepresentableBy Y)

local notation "L" => Y.hom ≫ pullback.fst p axis
local notation "R" => Y.hom ≫ pullback.snd p axis

theorem projective_unique (a b : Z ⟶ projectiveLine ℂ) (h : a ≫ axis = b ≫ axis)
    (t : cartesianStableFamily model a ⟶ cartesianStableFamily model b) : a = b := by
  obtain ⟨W,⟨d⟩,_⟩ := exists_actualStableChartPullback axis axis model model (by decide)
  obtain ⟨u,hu,hv⟩ := compare_lift d a b h t
  exact hu.symm.trans ((congrArg (u ≫ ·) (self_comparison_eq d)).trans hv)

include e in
theorem projective_mono : Mono (L) := by
  constructor
  intro Z u v h
  apply compare_ext e _ _ h
  have a := compare_read e u
  have b := compare_read e v
  rw [h] at a
  exact projective_unique _ _ (a.1.symm.trans b.1) (inv a.2.some ≫ b.2.some)

theorem projective_open_closed (p : S ⟶ ground) (F : StableMarkedCurveFamily S 0 4) :
    ∃ Y : Over (pullback p axis),
      Nonempty ((actualStableChartComparison p axis F model).obj.RepresentableBy Y) ∧
      IsOpenImmersion (Y.hom ≫ pullback.fst p axis) ∧
      IsClosedImmersion (Y.hom ≫ pullback.fst p axis) := by
  let _ : IsProper axis := ProjectiveLineRigidity.lineStructure_proper ℂ
  obtain ⟨W,⟨d⟩,hc,hl⟩ := closed_diagonal (pullback.fst p axis ≫ p)
    (cartesianStableFamily F (pullback.fst p axis))
    (cartesianStableFamily model (pullback.snd p axis)) (by decide)
  have e' : (actualStableChartComparison p axis F model).obj.RepresentableBy W := d
  let _ := projective_mono e'
  let _ := projection_etale e'
  have hp : IsProper (W.hom ≫ pullback.fst p axis) := by infer_instance
  exact ⟨W,⟨e'⟩,IsOpenImmersion.of_flat_of_mono _,
    (IsClosedImmersion.iff_isFinite_and_mono _).mpr
      ⟨(IsFinite.iff_isProper_and_locallyQuasiFinite _).mpr ⟨hp, inferInstance⟩, inferInstance⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart

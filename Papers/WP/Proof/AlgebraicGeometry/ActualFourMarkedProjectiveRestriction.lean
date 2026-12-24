import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveTests

/-! Testing the projective comparison above one of the three conic charts. -/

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



open SmoothParameterChanges

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S Z : Scheme.{0}} {p : S ⟶ ground} {F : StableMarkedCurveFamily S 0 4}
    {Y : Over (pullback p axis)}
    (e : (actualStableChartComparison p axis F model).obj.RepresentableBy Y)

local notation "L" => Y.hom ≫ pullback.fst p axis
local notation "R" => Y.hom ≫ pullback.snd p axis

variable (i : Fin 3)

local notation "I" => openPatch ℂ i
local notation "A" => affineChart (labelPermutation i)

def patch_change (z : Z ⟶ Patch ℂ) :
    cartesianStableFamily model (z ≫ I) ⟶ cartesianStableFamily A z :=
  (cartesianStableFamilyComposition I z).inv.app model ≫
    (cartesianStableFamilyFunctor z).map (global_patch_comparison i)

include e in
theorem on_patch (y : Z ⟶ S) (z : Z ⟶ Patch ℂ) :
    (∃ u : Z ⟶ Y.left, u ≫ L = y ∧ u ≫ R = z ≫ I) ↔
      (y ≫ p = z ≫ base ∧ Nonempty (cartesianStableFamily F y ⟶ cartesianStableFamily A z)) := by
  constructor
  · rintro ⟨u,rfl,h⟩
    have a := compare_read e u
    rw [h] at a
    exact ⟨by rw [a.1, Category.assoc, global_patch_ground], ⟨a.2.some ≫ patch_change i z⟩⟩
  rintro ⟨h,⟨a⟩⟩
  exact compare_lift e y (z ≫ I) (by rw [Category.assoc, global_patch_ground, h])
    (a ≫ inv (patch_change i z))

include e in
theorem patch_iso {W : Over (pullback p base)}
    (d : (actualStableChartComparison p base F A).obj.RepresentableBy W) :
    ∃ a : pullback (R) (I) ≅ W.left,
      a.hom ≫ W.hom ≫ pullback.fst p base = pullback.fst (R) (I) ≫ L := by
  let f := pullback.fst (R) (I)
  let k := pullback.snd (R) (I)
  let l := W.hom ≫ pullback.fst p base
  let r := W.hom ≫ pullback.snd p base
  obtain ⟨h,⟨m⟩⟩ := (on_patch e i (f ≫ L) k).mp ⟨f,rfl,pullback.condition⟩
  obtain ⟨a,ha,hb⟩ := compare_lift d _ _ h m
  have w := compare_read d (𝟙 W.left)
  simp only [Category.id_comp] at w
  obtain ⟨u,hu,hv⟩ := (on_patch e i l r).mpr w
  let b := pullback.lift u r hv
  have hf : b ≫ f = u := pullback.lift_fst _ _ _
  have hk : b ≫ k = r := pullback.lift_snd _ _ _
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · apply pullback.hom_ext
    · change (a ≫ b) ≫ f = 𝟙 _ ≫ f
      rw [Category.assoc, hf, Category.id_comp]
      apply compare_ext e
      · rw [Category.assoc, hu]
        exact ha
      · rw [Category.assoc, hv, ← Category.assoc]
        exact (congrArg (· ≫ I) hb).trans pullback.condition.symm
    change (a ≫ b) ≫ k = 𝟙 _ ≫ k
    rw [Category.assoc, hk, Category.id_comp]
    exact hb
  apply compare_ext d
  · rw [Category.assoc, ha, ← Category.assoc, hf, hu, Category.id_comp]
  rw [Category.assoc, hb, hk, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves.FourChart

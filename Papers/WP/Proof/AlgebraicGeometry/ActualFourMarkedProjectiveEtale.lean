import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveRestriction

/-! Étaleness of the projection for the original projective family. -/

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

include e in
theorem projection_etale : Etale (L) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @Etale)
    ((ThreePatchBase.openCover ℂ).pullback₁ (R))
  intro i
  change Fin 3 at i
  change Etale (pullback.fst (R) (openPatch ℂ i) ≫ L)
  obtain ⟨W,d,h,_⟩ := conicAtlas p F
  obtain ⟨a,ha⟩ := patch_iso e i (d (labelPermutation i)).some
  rw [← ha]
  have ht := (h (labelPermutation i)).2.2.1
  infer_instance

variable {Y₀ : Over (pullback axis axis)}
    (d : (actualStableChartComparison axis axis model model).obj.RepresentableBy Y₀)
local notation "l" => Y₀.hom ≫ pullback.fst axis axis
local notation "r" => Y₀.hom ≫ pullback.snd axis axis

include d in
theorem projection_pair : Etale (l) ∧ Etale (r) := by
  have ht := projection_etale d
  obtain ⟨h,⟨a⟩⟩ := compare_read d (𝟙 Y₀.left)
  obtain ⟨s,hs,hk⟩ := compare_lift d _ _ h.symm (inv a)
  simp only [Category.id_comp] at hs hk
  have he : s ≫ s = 𝟙 _ := compare_ext d _ _
    (by rw [Category.assoc, hs, hk, Category.id_comp])
    (by rw [Category.assoc, hk, hs, Category.id_comp])
  let _ : IsIso s := ⟨s,he,he⟩
  exact ⟨ht, by rw [← hs]; infer_instance⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart

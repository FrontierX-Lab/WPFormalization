import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeAtlas

/-! Independent tangent directions for the singular points on any étale atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity


open WP.Geometry.Prestable PencilSlice StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "A" => TrivSqZeroExt ℂ ℂ
local notation "D" => Spec (CommRingCat.of (A))
local notation "red" => Spec.map (CommRingCat.ofHom
  (AlgHom.toRingHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ)))
local notation "d₀" => Spec.algebraMap ℂ (TrivSqZeroExt ℂ ℂ)

variable {g n : ℕ} {ι : Type} (Y : ι → StableMarkedFamilyOver K g n) (i : ι)
local notation "B" => (Y i)
local notation "p" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y i)))


local notation "o" => IsLocalRing.closedPoint ℂ

theorem independent_tangent (s : K ⟶ (B).base) (hs : s ≫ (B).ground = 𝟙 _)
    (z : K ⟶ pullback p s) (hz : z ≫ pullback.snd p s = 𝟙 _)
    (hn : ¬ SmoothAt (pullback.snd p s) (z o))
    (hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt Y d₀ L) :
    ∃ t : D ⟶ (B).base, red ≫ t = s ∧ t ≫ (B).ground = d₀ ∧
      (¬ ∃ v : D ⟶ (B).family.prestable.curve, red ≫ v = z ≫ pullback.fst p s ∧ v ≫ p = t) ∧
      ∀ y : K ⟶ pullback p s, y ≫ pullback.snd p s = 𝟙 _ →
        ¬ SmoothAt (pullback.snd p s) (y o) → y o ≠ z o →
          ∃ v : D ⟶ (B).family.prestable.curve, red ≫ v = y ≫ pullback.fst p s ∧ v ≫ p = t := by
  obtain ⟨L,b,hb,hm,hn',hl⟩ := independent_node (cartesianStableFamily (B).family s) z hz hn
  obtain ⟨t,ht,ht',he⟩ := all_sections_test Y i s hs L b hb hm (hc L)
  exact ⟨t,ht,ht',fun h => hn' ((he z hz).mp h),fun y hy hny hne =>
    (he y hy).mpr (hl y hy hny hne)⟩

end WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity

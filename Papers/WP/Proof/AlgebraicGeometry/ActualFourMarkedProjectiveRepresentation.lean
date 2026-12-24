import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveOnAffine

/-! The global four-marked family represents the original moduli problem over every complex base. -/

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

private theorem projective_factor (π : Equiv.Perm (Fin 4)) (z : Z ⟶ Patch ℂ) :
    ∃ w : Z ⟶ projectiveLine ℂ, z ≫ base = w ≫ axis ∧
      Nonempty (cartesianStableFamily (affineChart π) z ⟶ cartesianStableFamily model w) := by
  obtain ⟨W,⟨d⟩,hi⟩ := projective_on_affine π
  let t := W.hom ≫ pullback.fst (base) axis
  have h := compare_read d (z ≫ inv t)
  have ht : (z ≫ inv t) ≫ W.hom ≫ pullback.fst (base) axis = z := by
    change (z ≫ inv t) ≫ t = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [ht] at h
  exact ⟨_,h⟩

include e in
theorem projection_surjective : Surjective (L) := by
  obtain ⟨W,d,_,_,hs⟩ := conicAtlas p F
  constructor
  intro x
  obtain ⟨π,z,hz⟩ := hs x
  obtain ⟨h,⟨a⟩⟩ := compare_read (d π).some (𝟙 (W π).left)
  simp only [Category.id_comp] at h a
  obtain ⟨w,hw,⟨b⟩⟩ := projective_factor π ((W π).hom ≫ pullback.snd p (base))
  obtain ⟨u,hu,_⟩ := compare_lift e _ _ (h.trans hw) (a ≫ b)
  exact ⟨u z,by rw [← Scheme.Hom.comp_apply, hu]; exact hz⟩

/-- The full compactified four-pointed problem, with its original ordered sections.
The comparison to the projective family is an isomorphism over every test. -/
theorem projective_representation (p : S ⟶ ground) (F : StableMarkedCurveFamily S 0 4) :
    ∃ Y : Over (pullback p axis),
      Nonempty ((actualStableChartComparison p axis F model).obj.RepresentableBy Y) ∧
      IsIso (Y.hom ≫ pullback.fst p axis) := by
  obtain ⟨W,⟨d⟩,ho,_⟩ := projective_open_closed p F
  exact ⟨W,⟨d⟩,(isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨ho,projection_surjective d⟩⟩

/-- Unique classifying parameter, without choosing a local coordinate or a labelling. -/
theorem exists_unique_parameter (p : S ⟶ ground) (F : StableMarkedCurveFamily S 0 4) :
    ∃! z : S ⟶ projectiveLine ℂ, p = z ≫ axis ∧ Nonempty (F ⟶ cartesianStableFamily model z) := by
  obtain ⟨W,⟨d⟩,hi⟩ := projective_representation p F
  have t := compare_read d (inv (W.hom ≫ pullback.fst p axis))
  rw [IsIso.inv_hom_id, Category.id_comp] at t
  obtain ⟨h,⟨a⟩⟩ := t
  refine ⟨_,⟨h,⟨(cartesianStableFamilyIdentity.app F).inv ≫ a⟩⟩,?_⟩
  rintro y ⟨hy,⟨b⟩⟩
  exact projective_unique _ _ (hy.symm.trans h)
    (inv b ≫ (cartesianStableFamilyIdentity.app F).inv ≫ a)

end WP.AlgebraicGeometry.MarkedCurves.FourChart

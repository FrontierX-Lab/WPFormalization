import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopPinch

/-! Finiteness and surjectivity of the global pinching map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

theorem unchanged : P.V.ι ≫ P.m = P.w := P.local_id.w.trans (Category.id_comp _)

theorem identify_first : a ≫ P.m = point (z) ≫ P.j := by
  refine (congrArg (· ≫ P.m) P.a_eq.symm).trans ?_
  rw [Category.assoc,P.local_map.w,← Category.assoc,point_f]

theorem identify_second : b ≫ P.m = point (z) ≫ P.j := by
  refine (congrArg (· ≫ P.m) P.b_eq.symm).trans ?_
  rw [Category.assoc,P.local_map.w,← Category.assoc,point_l]

theorem onto : Surjective P.m := by
  constructor
  intro x
  rcases P.covers.symm.le (Set.mem_univ x) with ⟨y,rfl⟩ | ⟨t,rfl⟩
  · by_cases hy : y = point (z) o
    · exact ⟨a o,by rw [← Scheme.Hom.comp_apply,P.identify_first,hy,Scheme.Hom.comp_apply]⟩
    obtain ⟨r,hr⟩ := (away_range P.f P.l).ge (show y ∈ away P.f P.l from hy)
    refine ⟨P.u r.val,?_⟩
    rw [← Scheme.Hom.comp_apply,P.local_map.w,Scheme.Hom.comp_apply]
    exact congrArg P.j hr
  exact ⟨P.V.ι t,by rw [← Scheme.Hom.comp_apply,P.unchanged]⟩

theorem finite : IsFinite P.m := by
  let C := cover P.j P.w P.covers
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) C).mpr
  intro i
  cases i
  · change IsFinite (pullback.snd P.m P.j)
    have hf : IsFinite (p) := (IsFinite.SpecMap_iff _).mpr
      (RingHom.finite_algebraMap.mpr (twoRationalPointsPinch_finite _ _ P.ne))
    rw [← P.local_map.isoPullback_inv_snd]
    infer_instance
  change IsFinite (pullback.snd P.m P.w)
  rw [← P.local_id.isoPullback_inv_snd]
  infer_instance

theorem finite_type [LocallyOfFiniteType q] : LocallyOfFiniteType P.d := by
  let C := cover P.j P.w P.covers
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) C).mpr
  intro i
  cases i
  · change LocallyOfFiniteType (P.j ≫ P.d)
    rw [P.hd]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (twoRationalPointsPinch_finiteType _ _ P.ne))
  change LocallyOfFiniteType (P.w ≫ P.d)
  rw [← P.unchanged,Category.assoc,P.over_base]
  infer_instance

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

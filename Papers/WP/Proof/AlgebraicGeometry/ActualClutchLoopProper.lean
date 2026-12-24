import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFinite

/-! Properness descends to the pinched curve across the finite quotient. -/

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

/-- The diagonal argument for nilpotent thickenings also applies to a
finite surjective partial normalization. -/
theorem proper_of_finite (a : X ⟶ Y) [Surjective a] [IsFinite a]
    (d : Y ⟶ Z) [LocallyOfFiniteType d] [IsProper (a ≫ d)] : IsProper d := by
  let q := a ≫ d
  let b := pullback.map q q d d a a (𝟙 Z)
    (show a ≫ d = q ≫ 𝟙 Z from (Category.comp_id _).symm)
    (show a ≫ d = q ≫ 𝟙 Z from (Category.comp_id _).symm)
  let _ : IsFinite b := MorphismProperty.pullbackMap (P := @IsFinite)
    (inferInstance : IsFinite a) (inferInstance : IsFinite a) rfl rfl
  have hb : a ≫ pullback.diagonal d = pullback.diagonal q ≫ b := by
    apply pullback.hom_ext <;> simp [b]
  let _ : UniversallyClosed (a ≫ pullback.diagonal d) := by rw [hb]; infer_instance
  let _ : UniversallyClosed (pullback.diagonal d) :=
    UniversallyClosed.of_comp_surjective a (pullback.diagonal d)
  let _ : IsSeparated d := (isSeparated_iff d).mpr
    (IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal d).isClosedMap.isClosed_range)
  let _ : UniversallyClosed d := UniversallyClosed.of_comp_surjective a d
  exact ⟨⟩

theorem proper [IsProper q] : IsProper P.d := by
  let _ := P.onto
  let _ := P.finite
  let _ := P.finite_type
  let _ : IsProper (P.m ≫ P.d) := by rw [P.over_base]; infer_instance
  exact proper_of_finite P.m P.d

def origin : P.Y := P.j (point (z) o)

theorem first : P.m (a o) = P.origin := by
  rw [← Scheme.Hom.comp_apply,P.identify_first]
  rfl

theorem second : P.m (b o) = P.origin := by
  rw [← Scheme.Hom.comp_apply,P.identify_second]
  rfl

theorem off_origin {x : P.Y} (hx : x ≠ P.origin) : x ∈ Set.range P.w := by
  let _ := P.onto
  obtain ⟨y,rfl⟩ := P.m.surjective x
  have hy : y ∈ P.V := (P.complement y).mpr
    ⟨fun h => hx ((congrArg P.m h).trans P.first),
    fun h => hx ((congrArg P.m h).trans P.second)⟩
  exact ⟨⟨y,hy⟩,by rw [← P.unchanged]; rfl⟩

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

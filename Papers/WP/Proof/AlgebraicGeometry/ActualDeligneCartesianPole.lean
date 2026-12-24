import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneComponentRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleDegreeOne

/-! Pulling a local simple pole and the complementary open across a
Cartesian square with a rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable


variable {K : Type} [Field K] {Y Z : Scheme.{0}}
    (y : pt K ⟶ Y) [IsClosedImmersion y]
local notation "res" => openCoefficientRestriction
local notation "D" => actualSectionComplement y
local notation "o" => IsLocalRing.closedPoint K

theorem zero_open {V : Y.Opens} (hV : IsAffineOpen V) (hy : y o ∈ V)
    (t : Γ(Y,V)) (he : RingHom.ker (y.app V).hom = Ideal.span {t}) :
    Y.basicOpen t = V ⊓ D := by
  have h : Set.range y ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (o)]
    exact hy
  let j := IsOpenImmersion.lift V.ι y h
  have hj : j ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
  apply actualRationalPoint_basicOpen_eq_complement hV j y hj t
  rw [← actualRationalPoint_kernelOnAffineOpen hV j y hj, Scheme.Hom.ker_apply]
  exact he

theorem pull_generator {V : Y.Opens} (hV : IsAffineOpen V) (hy : y o ∈ V)
    (t : Γ(Y,V)) (hr : IsRegular t) (he : RingHom.ker (y.app V).hom = Ideal.span {t})
    (f : Z ⟶ Y) (z : pt K ⟶ Z) (hc : IsPullback z (𝟙 _) f y) (ha : IsAffineOpen (f ⁻¹ᵁ V)) :
    RingHom.ker (z.app (f ⁻¹ᵁ V)).hom = Ideal.span {f.app V t} := by
  have h := zero_open y hV hy t he
  have hu : IsUnit (res (inf_le_left : V ⊓ D ≤ V) t) := by
    let l : V ⊓ D ≤ Y.basicOpen t := h.ge
    have hh : IsUnit (res (Y.basicOpen_le t) t) := Y.toRingedSpace.isUnit_res_basicOpen t
    have hh' := hh.map (res l)
    rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans] at hh'
    exact hh'
  obtain ⟨u,hu'⟩ := hu
  let s : ActualMarkSimplePole y V := {
    U := ⟨V,hV⟩
    inside := le_rfl
    covers := by
      rintro _ ⟨b,rfl⟩
      rw [Subsingleton.elim b (o)]
      exact hy
    t := t
    regular := hr
    generator := by rw [Scheme.Hom.ker_apply]; exact he
    basic := h
    a := 0
    f := ↑(u⁻¹)
    pole := by
      change res (inf_le_left : V ⊓ D ≤ V) t * res (le_refl (V ⊓ D)) (↑(u⁻¹)) =
        res (inf_le_left : V ⊓ D ≤ V) (1 + t * 0)
      rw [← hu', openCoefficientRestriction_refl, RingHom.id_apply, Units.mul_inv,
        mul_zero,add_zero,map_one] }
  have hk := s.pulledBackGenerator hc ha
  let _ : IsClosedImmersion z := by
    rw [← hc.isoPullback_hom_fst]
    infer_instance
  rw [Scheme.Hom.ker_apply] at hk
  exact hk

theorem pull_complement (f : Z ⟶ Y) (z : pt K ⟶ Z) [IsClosedImmersion z]
    (hc : IsPullback z (𝟙 _) f y) : f ⁻¹ᵁ D = actualSectionComplement z := by
  have he : z.ker = y.ker.comap f := by
    rw [← hc.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion y f
  have hr : Set.range z = f ⁻¹' Set.range y := by
    rw [← z.isClosedEmbedding.isClosed_range.closure_eq,
      ← y.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker,
      ← Scheme.Hom.support_ker, he, Scheme.IdealSheafData.support_comap]
    rfl
  apply SetLike.coe_injective
  change f ⁻¹' (Set.range y)ᶜ = (Set.range z)ᶜ
  rw [hr]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOpenImage

/-! On a principal open away from the origin the pinching map is an isomorphism. -/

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
variable (f l : B →ₐ[K] K)

local notation "D" => (f.equalizer l)
local notation "p" => Spec.algebraMap D B
local notation "z" => actualPinchOriginResidue f l

theorem point_f : point f ≫ p = point (z) := by
  unfold point Spec.algebraMap
  rw [← Spec.map_comp]
  rfl

theorem point_l : point l ≫ p = point (z) := by
  unfold point Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => a.property.symm))

theorem principal (a : D) (ha : (z) a = 0) :
    IsIso (p ∣_ (PrimeSpectrum.basicOpen a)) := by
  let T := Localization.Away (a : B)
  let _ : Algebra D T := ((algebraMap B T).comp (algebraMap D B)).toAlgebra
  let _ : IsLocalization.Away ((D).val a) T :=
    inferInstanceAs (IsLocalization.Away (a : B) (Localization.Away (a : B)))
  let _ : IsLocalization.Away a T := by
    refine BranchTrace.open_image (D).val Subtype.val_injective a ?_ (fun _ => rfl)
    intro b
    refine ⟨⟨(a : B) * b,?_⟩,rfl⟩
    change f ((a : B) * b) = l ((a : B) * b)
    change f a.val = 0 at ha
    rw [map_mul,map_mul,← show f a.val = l a.val from a.property,ha,zero_mul,zero_mul]
  let u := Spec.algebraMap B T
  let v := Spec.algebraMap D T
  let _ : IsOpenImmersion u := IsOpenImmersion.of_isLocalization (a : B)
  let _ : IsOpenImmersion v := IsOpenImmersion.of_isLocalization a
  have hu : u.opensRange = PrimeSpectrum.basicOpen (a : B) :=
    Opens.ext (PrimeSpectrum.localization_away_comap_range T _)
  have hv : v.opensRange = PrimeSpectrum.basicOpen a :=
    Opens.ext (PrimeSpectrum.localization_away_comap_range T _)
  have he : u ≫ p = 𝟙 _ ≫ v := by
    rw [Category.id_comp]
    unfold u v Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  have hp : p ⁻¹ᵁ v.opensRange = u.opensRange := by
    rw [hu,hv]
    rfl
  have h := (IsOpenImmersion.isPullback (𝟙 _) u v p he hp).flip
  rw [← hv]
  apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _) (morphismRestrictOpensRange p v)).mpr
  change IsIso (pullback.snd p v)
  rw [← h.isoPullback_inv_snd]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

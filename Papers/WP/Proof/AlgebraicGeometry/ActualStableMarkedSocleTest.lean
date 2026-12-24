import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleChart
import Mathlib.Algebra.DualNumber

/-! Evaluate the displacement on reduced test rings, before and after
restriction of the actual open chart. No coefficient field of the Artinian
base is chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {C D : Type} [CommRing C] [CommRing D]

/-- Extend both coefficients along a map of test rings. -/
def actualSocleDualMap (u : C →+* D) : C[ε] →+* D[ε] where
  toFun x := ⟨u x.fst, u x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)
    {A : Type} [CommRing A] [Algebra B A] [Module.Flat B A]
    [_root_.IsReduced C] [_root_.IsReduced D]

private abbrev J (B : Type) [CommRing B] [IsLocalRing B] (A : Type) [CommRing A] [Algebra B A] :=
  (IsLocalRing.maximalIdeal B).map (algebraMap B A)

omit [Module.Flat B A] in
/-- Evaluation on a reduced ring factors through the closed fibre. -/
def actualSocleEval (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    [Algebra B A] (u : A →+* C) : (A ⧸ J B A) →+* C :=
  Ideal.Quotient.lift (J B A) u (by
    change J B A ≤ RingHom.ker u
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    exact isNilpotent_iff_eq_zero.mp
      (((Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr hb).map
        (algebraMap B A)).map u))

namespace ActualSocleAffineLift

variable {X : Scheme.{0}} {a : X ⟶ X} {j : Spec (CommRingCat.of A) ⟶ X}
    (L : ActualSocleAffineLift x a j)

/-- An infinitesimal lift of an arbitrary reduced point in an affine chart. -/
def test (u : A →+* C) : A →+* C[ε] where
  toFun z := ⟨u z, actualSocleEval B u (L.displacement x hx hm hk z)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by
    apply TrivSqZeroExt.ext
    · exact map_mul u z w
    rw [DualNumber.snd_mul]
    change actualSocleEval B u (L.displacement x hx hm hk (z * w)) =
      u z * actualSocleEval B u (L.displacement x hx hm hk w) +
      actualSocleEval B u (L.displacement x hx hm hk z) * u w
    rw [Derivation.leibniz, map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
      mul_comm _ (u w)]
    rfl

/-- The second coordinate reads every representative of the actual coefficient. -/
theorem test_snd (u : A →+* C) (z t : A)
    (ht : Ideal.Quotient.mk (J B A) t = L.displacement x hx hm hk z) :
    (L.test x hx hm hk u z).snd = u t := by
  change actualSocleEval B u (L.displacement x hx hm hk z) = _
  rw [← ht]
  rfl

/-- The lifted point is constant exactly when every displacement coefficient
vanishes at the original point. -/
theorem test_constant_iff (u : A →+* C) :
    L.test x hx hm hk u = (algebraMap C C[ε]).comp u ↔
      ∀ z t : A, Ideal.Quotient.mk (J B A) t = L.displacement x hx hm hk z → u t = 0 := by
  constructor
  · intro h z t ht
    rw [← L.test_snd x hx hm hk u z t ht, h]
    rfl
  · intro h
    apply RingHom.ext
    intro z
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (L.displacement x hx hm hk z)
    exact TrivSqZeroExt.ext rfl ((L.test_snd x hx hm hk u z t ht).trans (h z t ht))

/-- Functoriality of reduced tests, including maps that are not local. -/
theorem test_comp (u : A →+* C) (v : C →+* D) :
    (actualSocleDualMap v).comp (L.test x hx hm hk u) = L.test x hx hm hk (v.comp u) := by
  apply RingHom.ext
  intro z
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (L.displacement x hx hm hk z)
  refine TrivSqZeroExt.ext rfl ?_
  change v (L.test x hx hm hk u z).snd = _
  rw [L.test_snd x hx hm hk u z t ht, L.test_snd x hx hm hk (v.comp u) z t ht]
  rfl

/-- Substitution in a smaller affine chart computes the same infinitesimal point. -/
theorem test_restrict [Mono j] {R : Type} [CommRing R] [Algebra B R] [Module.Flat B R]
    {i : Spec (CommRingCat.of R) ⟶ X} (M : ActualSocleAffineLift x a i)
    (f : A →ₐ[B] R) (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j = i) (u : R →+* C) :
    L.test x hx hm hk (u.comp f.toRingHom) = (M.test x hx hm hk u).comp f.toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (L.displacement x hx hm hk z)
  have he : Ideal.Quotient.mk (J B R) (f t) = M.displacement x hx hm hk (f z) := by
    rw [← L.displacement_naturality x hx hm hk M f hf z, ← ht]
    rfl
  refine TrivSqZeroExt.ext rfl ?_
  exact (L.test_snd x hx hm hk (u.comp f.toRingHom) z t ht).trans
    (M.test_snd x hx hm hk u (f z) (f t) he).symm

/-- A compatible contraction has constant first-order image. -/
theorem test_contracted {Y : Scheme.{0}} (c : X ⟶ Y)
    (hc : a ≫ c = c) {R : Type} [CommRing R] [Algebra B R]
    (i : Spec (CommRingCat.of R) ⟶ Y) [Mono i]
    (f : R →ₐ[B] A) (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ i = j ≫ c)
    (u : A →+* C) :
    (L.test x hx hm hk u).comp f.toRingHom = (algebraMap C C[ε]).comp (u.comp f.toRingHom) := by
  apply RingHom.ext
  intro z
  refine TrivSqZeroExt.ext rfl ?_
  change actualSocleEval B u (L.displacement x hx hm hk (f z)) = 0
  rw [L.displacement_contracted x hx hm hk c hc i f hf z, map_zero]

end ActualSocleAffineLift

end WP.AlgebraicGeometry.MarkedCurves

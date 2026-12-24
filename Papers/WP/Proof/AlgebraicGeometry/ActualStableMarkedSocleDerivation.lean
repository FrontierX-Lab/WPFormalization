import Mathlib.RingTheory.Derivation.ToSquareZero
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! The displacement of a marked automorphism across a principal socle extension.
Flatness makes the displacement a derivation with values in the actual closed fibre. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B : Type} [CommRing B] [IsLocalRing B] (A : Type) [CommRing A] [Algebra B A]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)

private abbrev I := Ideal.span ({algebraMap B A x} : Set A)
private abbrev J (B : Type) [CommRing B] [IsLocalRing B] (A : Type) [CommRing A] [Algebra B A] :=
  (IsLocalRing.maximalIdeal B).map (algebraMap B A)

private def mult : A →ₗ[A] I A x where
  toFun a := ⟨a * algebraMap B A x, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
  map_add' a b := Subtype.ext (add_mul a b _)
  map_smul' a b := Subtype.ext (mul_assoc a b _)

include hk in
private theorem fibre_le_kernel : J B A ≤ LinearMap.ker (mult A x) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change algebraMap B A r * algebraMap B A x = 0
  rw [← map_mul, hk r hr, map_zero]

include hx in
private theorem kernel_le_fibre [Module.Flat B A] : LinearMap.ker (mult A x) ≤ J B A := by
  intro a ha
  have he : a * algebraMap B A x = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  have hrel : (∑ _ : Unit, x • a) = 0 := by
    simp only [Fintype.sum_unique, Algebra.smul_def, mul_comm _ a, he]
  obtain ⟨k, r, y, hsum, hzero⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => x)
      (x := fun _ => a) hrel
  rw [show a = ∑ j, r () j • y j from hsum ()]
  apply Submodule.sum_mem
  intro j _
  have hz : x * r () j = 0 := by simpa only [Fintype.sum_unique] using hzero j
  have hmj : r () j ∈ IsLocalRing.maximalIdeal B := by
    intro hu
    exact hx (hu.mul_right_cancel (hz.trans (zero_mul _).symm))
  rw [Algebra.smul_def, mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmj)

include hx hk in
/-- Multiplication by a nonzero socle element identifies the closed fibre with
the corresponding ideal in any flat algebra. -/
def actualSocleFibreEquiv [Module.Flat B A] : (A ⧸ J B A) ≃ₗ[A] I A x := by
  let f := (J B A).liftQ (mult A x) (fibre_le_kernel A x hk)
  apply LinearEquiv.ofBijective f
  refine ⟨LinearMap.ker_eq_bot.mp ?_, ?_⟩
  · exact Submodule.ker_liftQ_eq_bot _ _ _ (kernel_le_fibre A x hx)
  · intro y
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp y.property
    exact ⟨Ideal.Quotient.mk (J B A) a, Subtype.ext ha⟩

include hx hk in
theorem actualSocleFibreEquiv_apply [Module.Flat B A] (a : A) :
    (actualSocleFibreEquiv A x hx hk (Ideal.Quotient.mk (J B A) a) : A) =
      a * algebraMap B A x := rfl

include hm hk in
private theorem square_zero : I A x ^ 2 = ⊥ := by
  rw [I, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, pow_two, ← map_mul,
    hk x hm, map_zero]

variable [Module.Flat B A] (f : A →ₐ[B] A)
    (hf : (Ideal.Quotient.mkₐ B (I A x)).comp f = IsScalarTower.toAlgHom B A (A ⧸ I A x))

include hx hm hk hf in
/-- A lift of the identity over the quotient by the socle element has a
canonical displacement derivation into the closed-fibre algebra. -/
def actualSocleDisplacement : Derivation B A (A ⧸ J B A) :=
  (actualSocleFibreEquiv A x hx hk).symm.compDer
    (derivationToSquareZeroOfLift (I A x) (square_zero A x hm hk) f hf)

include hx hm hk hf in
theorem actualSocleDisplacement_spec (a : A) :
    (actualSocleFibreEquiv A x hx hk (actualSocleDisplacement A x hx hm hk f hf a) : A) =
      f a - a := by
  change ((actualSocleFibreEquiv A x hx hk) ((actualSocleFibreEquiv A x hx hk).symm
    (derivationToSquareZeroOfLift (I A x) (square_zero A x hm hk) f hf a)) : A) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

include hx hm hk hf in
/-- The original affine map is determined by its closed-fibre displacement. -/
theorem actualSocleDisplacement_zero_iff :
    actualSocleDisplacement A x hx hm hk f hf = 0 ↔ f = AlgHom.id B A := by
  constructor
  · intro h
    ext a
    have he := actualSocleDisplacement_spec A x hx hm hk f hf a
    rw [h, Derivation.zero_apply, map_zero] at he
    exact sub_eq_zero.mp he.symm
  · intro h
    ext a
    apply (actualSocleFibreEquiv A x hx hk).injective
    apply Subtype.ext
    rw [actualSocleDisplacement_spec, h, AlgHom.id_apply, sub_self, Derivation.zero_apply, map_zero]
    rfl

/-- The closed-fibre restriction of any affine test map. -/
def actualSocleFibreMap {C : Type} [CommRing C] [Algebra B C] (u : A →ₐ[B] C) :
    A ⧸ J B A →+* C ⧸ J B C :=
  Ideal.quotientMap (J B C) u.toRingHom (by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change u (algebraMap B A r) ∈ J B C
    rw [u.commutes]
    exact Ideal.mem_map_of_mem _ hr)

include hx hm hk hf in
/-- Displacements agree on overlapping charts whenever the lifted maps agree. -/
theorem actualSocleDisplacement_naturality {C : Type} [CommRing C] [Algebra B C]
    [Module.Flat B C] (g : C →ₐ[B] C)
    (hg : (Ideal.Quotient.mkₐ B (I C x)).comp g = IsScalarTower.toAlgHom B C (C ⧸ I C x))
    (u : A →ₐ[B] C) (hu : u.comp f = g.comp u) (a : A) :
    actualSocleFibreMap A u (actualSocleDisplacement A x hx hm hk f hf a) =
      actualSocleDisplacement C x hx hm hk g hg (u a) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (actualSocleDisplacement A x hx hm hk f hf a)
  have h := actualSocleDisplacement_spec A x hx hm hk f hf a
  rw [← hb, actualSocleFibreEquiv_apply] at h
  apply (actualSocleFibreEquiv C x hx hk).injective
  apply Subtype.ext
  rw [actualSocleDisplacement_spec, ← hb, actualSocleFibreMap,
    Ideal.quotientMap_mk, actualSocleFibreEquiv_apply]
  change u b * algebraMap B C x = g (u a) - u a
  rw [← u.commutes x, ← map_mul, h, map_sub]
  exact congrArg (· - u a) (DFunLike.congr_fun hu a)

include hx hm hk hf in
/-- The closed-fibre derivation vanishes at every section fixed by the lift. -/
theorem actualSocleDisplacement_mark_zero (u : A →ₐ[B] B) (hu : u.comp f = u) (a : A) :
    actualSocleFibreMap A u (actualSocleDisplacement A x hx hm hk f hf a) = 0 := by
  let g := AlgHom.id B B
  have hg : (Ideal.Quotient.mkₐ B (I B x)).comp g =
      IsScalarTower.toAlgHom B B (B ⧸ I B x) := by ext
  rw [actualSocleDisplacement_naturality A x hx hm hk f hf g hg u
    (by rw [hu]; rfl) a, (actualSocleDisplacement_zero_iff B x hx hm hk g hg).mpr rfl]
  rfl

end WP.AlgebraicGeometry.MarkedCurves

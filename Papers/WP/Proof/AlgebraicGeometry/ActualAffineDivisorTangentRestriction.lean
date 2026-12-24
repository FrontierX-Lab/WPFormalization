import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Nullstellensatz

/-! An actual affine derivation fixing the rational points of a reduced
closed divisor takes values in its ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [IsReduced B] [Algebra.FiniteType K B]

private theorem zero_of_all_affine_points (x : B) (h : ∀ p : B →ₐ[K] K, p x = 0) : x = 0 := by
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  have hx : x ∈ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨_, hm⟩
    let : m.IsMaximal := hm
    let : Field (B ⧸ m) := Ideal.Quotient.field m
    let : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
    let p : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply p.injective
    rw [map_zero]
    exact h (p.comp (Ideal.Quotient.mkₐ K m))
  obtain ⟨n, hn⟩ := hx
  exact IsNilpotent.eq_zero ⟨n, Ideal.mem_bot.mp hn⟩

variable (π : A →ₐ[K] B) (d : Derivation K A A)
  (hd : ∀ (p : B →ₐ[K] K) (a : A), p (π (d a)) = 0)

include hd in
private theorem derivation_mem_divisorIdeal (a : A) : d a ∈ RingHom.ker π.toRingHom :=
  RingHom.mem_ker.mpr (zero_of_all_affine_points (π (d a)) (fun p => hd p a))

/-- A derivation fixing all rational divisor points factors through the
actual ideal of that reduced affine divisor. -/
def actualAffineDivisorDerivation : Derivation K A (RingHom.ker π.toRingHom) where
  toLinearMap := d.toLinearMap.codRestrict ((RingHom.ker π.toRingHom).restrictScalars K)
    (derivation_mem_divisorIdeal π d hd)
  map_one_eq_zero' := Subtype.ext d.map_one_eq_zero
  leibniz' a b := Subtype.ext (d.leibniz a b)

/-- The same derivation is read on the actual Kähler differential, with
values in the original closed divisor ideal. -/
def actualAffineDivisorDifferential : Ω[A⁄K] →ₗ[A] (RingHom.ker π.toRingHom) :=
  (actualAffineDivisorDerivation π d hd).liftKaehlerDifferential

@[simp] theorem actualAffineDivisorDifferential_apply (a : A) :
    (actualAffineDivisorDifferential π d hd (KaehlerDifferential.D K A a) : A) = d a :=
  congrArg Subtype.val (Derivation.liftKaehlerDifferential_comp_D
    (actualAffineDivisorDerivation π d hd) a)

/-- The dual of the logarithmic line in a given Cartier ideal frame is the
scalar of composition with the original derivation. -/
def actualAffineDivisorTangentFunctional (c : A ≃ₗ[A] RingHom.ker π.toRingHom) :
    ((RingHom.ker π.toRingHom) →ₗ[A] Ω[A⁄K]) →ₗ[A] A where
  toFun t := c.symm (actualAffineDivisorDifferential π d hd (t (c 1)))
  map_add' t s := by simp only [LinearMap.add_apply, map_add]
  map_smul' z t := by simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Vanishing of the actual logarithmic tangent functional kills the original
affine derivation. -/
theorem actualAffineDivisorTangentFunctional_eq_zero_iff
    (c : A ≃ₗ[A] RingHom.ker π.toRingHom) :
    actualAffineDivisorTangentFunctional π d hd c = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext a
    let t : (RingHom.ker π.toRingHom) →ₗ[A] Ω[A⁄K] := {
      toFun := fun x => c.symm x • KaehlerDifferential.D K A a
      map_add' x y := by rw [map_add, add_smul]
      map_smul' z x := by simp only [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply] }
    have ht : t (c 1) = KaehlerDifferential.D K A a := by
      change c.symm (c 1) • KaehlerDifferential.D K A a = _
      rw [LinearEquiv.symm_apply_apply, one_smul]
    have ht' := DFunLike.congr_fun h t
    change c.symm (actualAffineDivisorDifferential π d hd (t (c 1))) = 0 at ht'
    rw [ht] at ht'
    have hA : actualAffineDivisorDifferential π d hd (KaehlerDifferential.D K A a) = 0 :=
      c.symm.injective (ht'.trans (map_zero c.symm).symm)
    exact (actualAffineDivisorDifferential_apply π d hd a).symm.trans
      (congrArg Subtype.val hA)
  · intro h
    subst d
    have hDiff : actualAffineDivisorDifferential π (0 : Derivation K A A) hd = 0 := by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro a
      apply Subtype.ext
      exact actualAffineDivisorDifferential_apply π (0 : Derivation K A A) hd a
    ext t
    change c.symm (actualAffineDivisorDifferential π (0 : Derivation K A A) hd (t (c 1))) = 0
    rw [hDiff, LinearMap.zero_apply, map_zero]

/-- The logarithmic tangent functional is the actual scalar of composition
on the divisor ideal. -/
theorem actualAffineDivisorTangentFunctional_mul
    (c : A ≃ₗ[A] RingHom.ker π.toRingHom)
    (t : (RingHom.ker π.toRingHom) →ₗ[A] Ω[A⁄K]) (x : RingHom.ker π.toRingHom) :
    actualAffineDivisorTangentFunctional π d hd c t * (x : A) =
      (actualAffineDivisorDifferential π d hd (t x) : A) := by
  obtain ⟨a, rfl⟩ := c.surjective x
  let b := actualAffineDivisorTangentFunctional π d hd c t
  have hb : c b = actualAffineDivisorDifferential π d hd (t (c 1)) := by
    exact c.apply_symm_apply _
  have hc : c a = a • c 1 := by rw [← c.map_smul, smul_eq_mul, mul_one]
  have hbc' : b • c 1 = actualAffineDivisorDifferential π d hd (t (c 1)) := by
    rw [← c.map_smul, smul_eq_mul, mul_one, hb]
  have hbc : b * (c 1 : A) = (actualAffineDivisorDifferential π d hd (t (c 1)) : A) :=
    congrArg (fun x : RingHom.ker π.toRingHom => (x : A)) hbc'
  change b * (c a : A) = _
  calc
    b * (c a : A) = a * (b * (c 1 : A)) := by
      rw [hc]
      change b * (a * (c 1 : A)) = _
      ac_rfl
    _ = a * (actualAffineDivisorDifferential π d hd (t (c 1)) : A) := by rw [hbc]
    _ = (actualAffineDivisorDifferential π d hd (t (c a)) : A) := by
      rw [hc, map_smul, map_smul]
      rfl

/-- On an integral affine chart the scalar is independent of the chosen
Cartier generator. -/
theorem actualAffineDivisorTangentFunctional_frame_independent [IsDomain A]
    (c b : A ≃ₗ[A] RingHom.ker π.toRingHom) :
    actualAffineDivisorTangentFunctional π d hd c =
      actualAffineDivisorTangentFunctional π d hd b := by
  ext t
  have h : (c 1 : A) ≠ 0 := by
    intro hz
    have h' : c 1 = c 0 := by
      rw [map_zero]
      exact Subtype.ext hz
    exact one_ne_zero (c.injective h')
  apply mul_right_cancel₀ h
  rw [actualAffineDivisorTangentFunctional_mul, actualAffineDivisorTangentFunctional_mul]

end WP.AlgebraicGeometry.MarkedCurves

/-! The actual logarithmic tangent functional on a Cartier divisor
commutes with restriction to a smaller affine chart. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A C : Type} [Field K] [CommRing A] [CommRing C]
  [Algebra K A] [Algebra K C] [Algebra A C] [IsScalarTower K A C]

/-- The original scalar map on actual affine differentials. -/
def actualAffineTangentDifferentialMap : Ω[A⁄K] →ₗ[A] Ω[C⁄K] :=
  ((KaehlerDifferential.D K C).compAlgebraMap A).liftKaehlerDifferential

@[simp] theorem actualAffineTangentDifferentialMap_D (a : A) :
    actualAffineTangentDifferentialMap (K := K) (A := A) (C := C) (KaehlerDifferential.D K A a) =
      KaehlerDifferential.D K C (algebraMap A C a) :=
  Derivation.liftKaehlerDifferential_comp_D _ _

variable [IsAlgClosed K] {B D : Type} [CommRing B] [Algebra K B] [IsReduced B]
  [Algebra.FiniteType K B] [CommRing D] [Algebra K D] [IsReduced D] [Algebra.FiniteType K D]

variable (π : A →ₐ[K] B) (ρ : C →ₐ[K] D)
  (d : Derivation K A A) (e : Derivation K C C)
  (hd : ∀ (p : B →ₐ[K] K) (a : A), p (π (d a)) = 0)
  (he : ∀ (p : D →ₐ[K] K) (c : C), p (ρ (e c)) = 0)

/-- Evaluating the original derivation on a differential commutes with
restriction. The two affine derivations are compared on the original
functions by their actual scalar map. -/
theorem actualAffineDivisorDifferential_restrict
    (h : ∀ a, algebraMap A C (d a) = e (algebraMap A C a)) (ω : Ω[A⁄K]) :
    algebraMap A C (actualAffineDivisorDifferential π d hd ω : A) =
      (actualAffineDivisorDifferential ρ e he
        (actualAffineTangentDifferentialMap (K := K) ω) : C) := by
  let D₁ := (RingHom.ker π.toRingHom).subtype.comp (actualAffineDivisorDifferential π d hd)
  let D₂ := (RingHom.ker ρ.toRingHom).subtype.comp (actualAffineDivisorDifferential ρ e he)
  let f := (Algebra.linearMap A C).comp D₁
  let g := (D₂.restrictScalars A).comp (actualAffineTangentDifferentialMap (K := K))
  have hfg : f = g := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro a
    change algebraMap A C (actualAffineDivisorDifferential π d hd
        (KaehlerDifferential.D K A a) : A) =
      (actualAffineDivisorDifferential ρ e he
        (actualAffineTangentDifferentialMap (K := K) (KaehlerDifferential.D K A a)) : C)
    rw [actualAffineDivisorDifferential_apply, actualAffineTangentDifferentialMap_D,
      actualAffineDivisorDifferential_apply]
    exact h a
  exact DFunLike.congr_fun hfg ω

/-- The scalar of the original logarithmic tangent functional is unchanged
by restriction. The Cartier generator is compared in the actual target
divisor ideal, where its multiplication stays injective. -/
theorem actualAffineDivisorTangentFunctional_restrict
    (h : ∀ a, algebraMap A C (d a) = e (algebraMap A C a))
    (c : A ≃ₗ[A] RingHom.ker π.toRingHom) (c' : C ≃ₗ[C] RingHom.ker ρ.toRingHom)
    (t : (RingHom.ker π.toRingHom) →ₗ[A] Ω[A⁄K])
    (t' : (RingHom.ker ρ.toRingHom) →ₗ[C] Ω[C⁄K])
    (x' : RingHom.ker ρ.toRingHom) (hx : (x' : C) = algebraMap A C (c 1 : A))
    (hReg : Function.Injective fun z : C => z * (x' : C))
    (ht : actualAffineTangentDifferentialMap (K := K) (t (c 1)) = t' x') :
    algebraMap A C (actualAffineDivisorTangentFunctional π d hd c t) =
      actualAffineDivisorTangentFunctional ρ e he c' t' := by
  apply hReg
  change algebraMap A C (actualAffineDivisorTangentFunctional π d hd c t) * (x' : C) =
    actualAffineDivisorTangentFunctional ρ e he c' t' * (x' : C)
  rw [hx, ← map_mul, actualAffineDivisorTangentFunctional_mul]
  have hD := actualAffineDivisorDifferential_restrict π ρ d e hd he h (t (c 1))
  rw [hD, ht, ← actualAffineDivisorTangentFunctional_mul ρ e he c' t' x', hx]

end WP.AlgebraicGeometry.MarkedCurves

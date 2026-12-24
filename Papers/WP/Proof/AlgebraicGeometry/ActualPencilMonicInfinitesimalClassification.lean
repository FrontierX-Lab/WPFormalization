import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMonicVariation

/-! A deformation of a monogenic algebra is determined by the variation of its equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem derivation_on_polynomial (φ : R[X] →ₐ[R] B) (D : R[X] →ₗ[R] B)
    (h : ∀ f g, D (f * g) = φ f * D g + D f * φ g) (f : R[X]) :
    D f = φ (derivative f) * D X := by
  have h₁ : D 1 = 0 := by
    have hu := h 1 1
    rw [one_mul, map_one φ, one_mul, mul_one] at hu
    exact add_right_cancel (hu.symm.trans (zero_add _).symm)
  induction f using Polynomial.induction_on with
  | C a =>
    rw [derivative_C, map_zero, zero_mul,
      show C a = a • (1 : R[X]) by rw [Polynomial.smul_eq_C_mul, mul_one],
      map_smul, h₁, smul_zero]
  | add f g hf hg => rw [map_add, hf, hg, map_add, map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
      map_mul φ (derivative _) X, h, ih]
    ring

namespace Monic

variable {p : R[X]} (hp : p.Monic)
local notation "A" => AdjoinRoot p
local notation "π" => AdjoinRoot.mkₐ p
local notation "σ" => AdjoinRoot.modByMonicHom hp

variable [Nontrivial R] (hpos : 0 < p.natDegree)

theorem decompose (c : cycles R A) (D : R[X] →ₗ[R] A)
    (h₁ : D 1 = 0)
    (h : ∀ f g, D (f * g) = π f * D g + D f * π g + c.val (π f) (π g)) :
    ∃ f : changes R A, delta R A f = vary hp hpos (D p) - c := by
  let f := D.comp σ
  have hf : f 1 = 0 := by rw [show f 1 = D (σ 1) from rfl, rep_one hp hpos, h₁]
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Subtype.ext
  ext a b
  have e := congrArg D (rep_add hp (σ a * σ b))
  rw [map_add, h p, h (σ a), eq_zero, map_zero, LinearMap.zero_apply,
    zero_mul, zero_add, add_zero, map_mul π, eval_rep, eval_rep] at e
  change a * D (σ b) + D (σ a) * b - D (σ (a * b)) =
    D p * π ((σ a * σ b) /ₘ p) - c.val a b
  rw [show D (σ (a * b)) = _ from eq_sub_iff_add_eq.mpr e]
  abel

def classify : A →ₗ[R] Deformations R A :=
  (delta R A).range.mkQ.comp (vary hp hpos)

theorem surjective : Function.Surjective (classify hp hpos) := by
  intro x
  obtain ⟨c, rfl⟩ := (delta R A).range.mkQ_surjective x
  obtain ⟨f, hf⟩ := decompose hp hpos c (split π c) (split_one π c) (split_mul π c)
  refine ⟨split π c p, ?_⟩
  rw [classify, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨f, hf⟩

theorem ker_eq :
    LinearMap.ker (classify hp hpos) = (LinearMap.mulLeft R (π (derivative p))).range := by
  ext a
  change (delta R A).range.mkQ (vary hp hpos a) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨f, hf⟩
    let D := (LinearMap.mulLeft R a).comp (residue p) + f.val.comp (π).toLinearMap
    have h (u v : R[X]) : D (u * v) = π u * D v + D u * π v := by
      have e := DFunLike.congr_fun (DFunLike.congr_fun (congrArg Subtype.val hf) (π u)) (π v)
      change π u * f.val (π v) + f.val (π u) * π v - f.val (π u * π v) =
        a * residue p (σ (π u) * σ (π v)) at e
      change a * residue p (u * v) + f.val (π (u * v)) =
        π u * (a * residue p v + f.val (π v)) + (a * residue p u + f.val (π u)) * π v
      rw [residue_product hp, map_mul π, mul_add a, ← e]
      ring
    refine ⟨D X, (derivation_on_polynomial π D h p).symm.trans ?_⟩
    change a * residue p p + f.val (π p) = a
    rw [residue_self hp, eq_zero, map_zero, mul_one, add_zero]
  · rintro ⟨b, rfl⟩
    let D : R[X] →ₗ[R] A := (LinearMap.mulRight R b).comp ((π).toLinearMap.comp derivative)
    have h₁ : D 1 = 0 := by
      change π (derivative 1) * b = 0
      rw [derivative_one, map_zero, zero_mul]
    have h (u v : R[X]) : D (u * v) = π u * D v + D u * π v +
        (0 : cycles R A).val (π u) (π v) := by
      change π (derivative (u * v)) * b =
        π u * (π (derivative v) * b) + π (derivative u) * b * π v + 0
      rw [derivative_mul, map_add, map_mul, map_mul]
      ring
    obtain ⟨f, hf⟩ := decompose hp hpos 0 D h₁ h
    rw [sub_zero] at hf
    exact ⟨f, hf⟩

end Monic

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent

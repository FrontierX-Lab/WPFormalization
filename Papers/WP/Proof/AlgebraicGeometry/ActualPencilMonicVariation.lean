import Papers.WP.Proof.AlgebraicGeometry.ActualPencilInfinitesimalPolynomialSplit

/-! The first-order change of a monic equation and the multiplication it induces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

namespace Monic

variable {p : R[X]} (hp : p.Monic)
local notation "A" => AdjoinRoot p
local notation "π" => AdjoinRoot.mkₐ p
local notation "σ" => AdjoinRoot.modByMonicHom hp

def residue (p : R[X]) : R[X] →ₗ[R] AdjoinRoot p :=
  (AdjoinRoot.mkₐ p).toLinearMap.comp (divByMonicHom p)

theorem eq_zero (p : R[X]) : AdjoinRoot.mkₐ p p = 0 :=
  AdjoinRoot.mk_eq_zero.mpr (dvd_refl p)

include hp in
theorem residue_mul (f : R[X]) : residue p (p * f) = π f := by
  change π (p * f /ₘ p) = _
  rw [mul_divByMonic_cancel_left _ hp]

include hp in
theorem residue_self : residue p p = 1 := by
  simpa using residue_mul hp 1

theorem eval_rep (a : A) : π (σ a) = a := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.modByMonicHom_mk]
  have h := congrArg π (modByMonic_add_div f p)
  rw [map_add, map_mul, eq_zero, zero_mul, add_zero] at h
  exact h

theorem rep_add (f : R[X]) : σ (π f) + p * (f /ₘ p) = f := by
  rw [show π f = AdjoinRoot.mk p f from rfl, AdjoinRoot.modByMonicHom_mk]
  exact modByMonic_add_div _ _

theorem residue_rep (a : A) : residue p (σ a) = 0 := by
  have h := congrArg (residue p) (rep_add hp (σ a))
  rw [eval_rep, map_add, residue_mul hp] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem residue_product (f g : R[X]) :
    residue p (f * g) =
      π f * residue p g + residue p f * π g + residue p (σ (π f) * σ (π g)) := by
  have h : f * g = σ (π f) * σ (π g) + p * ((f /ₘ p) * g + σ (π f) * (g /ₘ p)) := by
    rw [show σ (π f) = f - p * (f /ₘ p) from eq_sub_iff_add_eq.mpr (rep_add hp f),
      show σ (π g) = g - p * (g /ₘ p) from eq_sub_iff_add_eq.mpr (rep_add hp g)]
    ring
  rw [h, map_add, residue_mul hp, map_add, map_mul π, map_mul π, eval_rep]
  change residue p _ + (residue p f * π g + π f * residue p g) = _
  abel

def defect (a : A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun b c => a * residue p (σ b * σ c))
    (by intros; rw [map_add, add_mul, map_add, mul_add])
    (by intros; rw [map_smul, smul_mul_assoc, map_smul, mul_smul_comm])
    (by intros; rw [map_add, mul_add, map_add, mul_add])
    (by intros; rw [map_smul, mul_smul_comm, map_smul, mul_smul_comm])

theorem defect_apply (a b c : A) : defect hp a b c = a * residue p (σ b * σ c) := rfl

variable [Nontrivial R] (hpos : 0 < p.natDegree)

include hpos in
theorem rep_one : σ 1 = 1 := by
  rw [← map_one (AdjoinRoot.mk p), AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hp).mpr]
  rw [degree_one, degree_eq_natDegree hp.ne_zero]
  exact_mod_cast hpos

include hpos in
theorem defect_mem (a : A) : defect hp a ∈ cycles R A := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [defect_apply, rep_one hp hpos, one_mul, residue_rep, mul_zero]
  · intro b c
    rw [defect_apply, defect_apply, mul_comm (σ b)]
  · intro b c d
    have h := congrArg (residue p) (mul_assoc (σ b) (σ c) (σ d))
    rw [residue_product hp (σ b * σ c), residue_product hp (σ b) (σ c * σ d),
      residue_rep, residue_rep, map_mul π, map_mul π, eval_rep, eval_rep, eval_rep,
      mul_zero, zero_mul, zero_add, add_zero] at h
    simp only [defect_apply]
    rw [show residue p (σ (b * c) * σ d) = _ from eq_sub_iff_add_eq.mpr
      ((add_comm _ _).trans h)]
    ring

def vary : A →ₗ[R] cycles R A where
  toFun a := ⟨defect hp a, defect_mem hp hpos a⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    ext x y
    simp only [Submodule.coe_add, LinearMap.add_apply, defect_apply, add_mul]
  map_smul' := by
    intro r a
    apply Subtype.ext
    ext x y
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, LinearMap.smul_apply,
      defect_apply, smul_mul_assoc]

end Monic

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent

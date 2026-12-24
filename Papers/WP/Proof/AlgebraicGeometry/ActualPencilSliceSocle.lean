import Mathlib.Tactic.LinearCombination
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceTangent

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

variable {K R S B : Type} [Field K] [CommRing R] [CommRing S] [CommRing B]
    (a : R →+* S) (w : S →+* K)

variable {A : Type} [CommRing A] [IsLocalRing A]

structure Socle (K A : Type) [Field K] [CommRing A] [IsLocalRing A] where
  σ : K →+* A
  ρ : A →+* K
  section_eq : ρ.comp σ = RingHom.id K
  e : A
  ne : e ≠ 0
  mem : e ∈ IsLocalRing.maximalIdeal A
  kill : ∀ b ∈ IsLocalRing.maximalIdeal A, b * e = 0

namespace Socle

variable (E : Socle K A)

abbrev I := Ideal.span ({E.e} : Set A)
abbrev q := Ideal.Quotient.mk E.I

def η : K →+ A where
  toFun x := E.σ x * E.e
  map_zero' := by simp
  map_add' x y := by rw [map_add, add_mul]

theorem ker : RingHom.ker E.ρ = IsLocalRing.maximalIdeal A :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective E.ρ
    fun k => ⟨E.σ k, DFunLike.congr_fun E.section_eq k⟩)

theorem scalar (b : A) : E.η (E.ρ b) = b * E.e := by
  change E.σ _ * _ = _
  apply sub_eq_zero.mp
  rw [← sub_mul]
  apply E.kill
  rw [← E.ker, RingHom.mem_ker, map_sub, ← RingHom.comp_apply, E.section_eq,
    RingHom.id_apply, sub_self]

theorem injective : Function.Injective E.η := by
  intro x y h
  have hxy : E.σ (x - y) * E.e = 0 := by
    rw [map_sub, sub_mul]
    exact sub_eq_zero.mpr h
  by_contra hn
  exact E.ne (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map E.σ).mul_right_eq_zero.mp hxy)

theorem diff {u v : A} (h : E.q u = E.q v) :
    ∃ k : K, u = v + E.η k := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  refine ⟨E.ρ b, ?_⟩
  rw [E.scalar, mul_comm, ← hb, add_sub_cancel]

theorem killed (d : K) : E.q (E.η d) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr ⟨E.σ d, mul_comm _ _⟩

theorem product (x y : A) (d k : K) :
    (x + E.η d) * (y + E.η k) = x * y + E.η (E.ρ x * k + d * E.ρ y) := by
  have h₀ : E.e * E.e = 0 := E.kill _ E.mem
  have h₁ : E.σ (E.ρ x) * E.e = x * E.e := E.scalar x
  have h₂ : E.σ (E.ρ y) * E.e = y * E.e := E.scalar y
  change (x + E.σ d * E.e) * (y + E.σ k * E.e) = _ + E.σ _ * E.e
  rw [map_add, map_mul, map_mul, add_mul (E.σ _ * E.σ _), mul_assoc (E.σ d) (E.σ (E.ρ y)),
    h₂, mul_right_comm (E.σ (E.ρ x)), h₁]
  linear_combination E.σ d * E.σ k * h₀

end Socle

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice

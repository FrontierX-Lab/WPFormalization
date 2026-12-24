import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! A faithful action on an integral affine scheme has rational points
with trivial stabilizer inside every nonempty principal open. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

variable (K : Type*) [Field K] [IsAlgClosed K]
    {B : Type*} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] [IsDomain B]

private theorem exists_rational_avoiding (x : B) (hx : x ≠ 0) :
    ∃ ev : B →ₐ[K] K, ev x ≠ 0 := by
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  by_contra! h
  have hx' : x ∈ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨_, hm⟩
    let : m.IsMaximal := hm
    let : Field (B ⧸ m) := Ideal.Quotient.field m
    let : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
    let ev : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply ev.injective
    rw [map_zero]
    exact h (ev.comp (Ideal.Quotient.mkₐ K m))
  obtain ⟨n, hn⟩ := hx'
  exact hx (IsNilpotent.eq_zero ⟨n, Ideal.mem_bot.mp hn⟩)

/-- Each prescribed principal open contains a rational point whose translates
are distinct from it. No rational point or free orbit is part of the input. -/
theorem exists_actualFaithfulDomainOrbitPoint (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G B] [FaithfulSMul G B] (a : B) (ha : a ≠ 0) :
    ∃ ev : B →ₐ[K] K, ev a ≠ 0 ∧ ∀ g : G, g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b := by
  classical
  let E := {g : G // g ≠ 1}
  let _ : Fintype E := Fintype.ofFinite E
  have separate (g : E) : ∃ b : B, g.val • b ≠ b := by
    by_contra! h
    exact g.property (eq_of_smul_eq_smul fun b : B => (h b).trans (one_smul G b).symm)
  choose b hb using separate
  let d (g : E) := g.val • b g - b g
  have hd : (∏ g : E, d g) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g _ => sub_ne_zero.mpr (hb g)
  obtain ⟨ev, hev⟩ := exists_rational_avoiding K _ (mul_ne_zero ha hd)
  rw [map_mul, map_prod] at hev
  refine ⟨ev, left_ne_zero_of_mul hev, fun g hg => ?_⟩
  let t : E := ⟨g, hg⟩
  have ht : ev (d t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hev) t (Finset.mem_univ t)
  unfold d at ht
  rw [map_sub] at ht
  exact ⟨b t, sub_ne_zero.mp ht⟩

end WP.NefFoundations

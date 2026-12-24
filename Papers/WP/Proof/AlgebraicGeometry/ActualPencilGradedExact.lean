import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFrame
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! The Koszul sequence of a covering pencil and the dimensions of its graded pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) (s t : A)

/-- Conditions on the section spaces in multiples of a fixed positive degree.
For a covering pencil the last condition follows from positive-degree H¹ vanishing. -/
structure ExactPencil : Prop where
  finite : ∀ n, FiniteDimensional K (G n)
  zero : G 0 = Submodule.span K ({1} : Set A)
  one : (1 : A) ≠ 0
  mul_s : ∀ n, ∀ x ∈ G n, x * s ∈ G (n + 1)
  mul_t : ∀ n, ∀ x ∈ G n, x * t ∈ G (n + 1)
  first : ∀ a ∈ G 0, ∀ b ∈ G 0, a * s + b * t = 0 → a = 0 ∧ b = 0
  detect : ∀ n, ∀ x ∈ G n, x * s = 0 → x * t = 0 → x = 0
  relation : ∀ n, ∀ a ∈ G (n + 1), ∀ b ∈ G (n + 1), a * s + b * t = 0 →
    ∃ x ∈ G n, x * t = a ∧ -(x * s) = b
  recurrence : ∀ n, 0 < n → ∀ w ∈ G (n + 2),
    ∃ a ∈ G (n + 1), ∃ b ∈ G (n + 1), a * s + b * t = w

namespace ExactPencil

variable {K G s t} (P : ExactPencil K G s t)

def pair (n : ℕ) : G n × G n →ₗ[K] G (n + 1) where
  toFun x := ⟨x.1.val * s + x.2.val * t,
    (G _).add_mem (P.mul_s n _ x.1.property) (P.mul_t n _ x.2.property)⟩
  map_add' x y := by
    apply Subtype.ext
    change (x.1.val + y.1.val) * s + (x.2.val + y.2.val) * t =
      (x.1.val * s + x.2.val * t) + (y.1.val * s + y.2.val * t)
    rw [add_mul, add_mul, add_add_add_comm]
  map_smul' k x := by
    apply Subtype.ext
    change (k • x.1.val) * s + (k • x.2.val) * t = k • (x.1.val * s + x.2.val * t)
    rw [smul_mul_assoc, smul_mul_assoc, smul_add]

def syzygy (n : ℕ) : G n →ₗ[K] G (n + 1) × G (n + 1) where
  toFun x := (⟨x.val * t, P.mul_t n _ x.property⟩,
    ⟨-(x.val * s), (G _).neg_mem (P.mul_s n _ x.property)⟩)
  map_add' x y := Prod.ext (Subtype.ext (add_mul _ _ _))
    (Subtype.ext ((congrArg Neg.neg (add_mul x.val y.val s)).trans (neg_add _ _)))
  map_smul' k x := Prod.ext (Subtype.ext (smul_mul_assoc _ _ _))
    (Subtype.ext ((congrArg Neg.neg (smul_mul_assoc k x.val s)).trans (smul_neg _ _).symm))

theorem pair_zero_injective : Function.Injective (P.pair 0) := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy⟩ := P.first _ x.property _ y.property
    (congrArg Subtype.val (LinearMap.mem_ker.mp hxy))
  exact (Submodule.mem_bot K).mpr (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

theorem syzygy_injective (n : ℕ) : Function.Injective (P.syzygy n) := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr ?_
  intro x hx
  have h := LinearMap.mem_ker.mp hx
  exact (Submodule.mem_bot K).mpr (Subtype.ext (P.detect n _ x.property
    (neg_eq_zero.mp (congrArg (fun z : G (n + 1) × G (n + 1) => z.2.val) h))
    (congrArg (fun z : G (n + 1) × G (n + 1) => z.1.val) h)))

theorem pair_kernel (n : ℕ) : LinearMap.ker (P.pair (n + 1)) = (P.syzygy n).range := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, hs, ht⟩ := P.relation n _ z.1.property _ z.2.property
      (congrArg Subtype.val (LinearMap.mem_ker.mp hz))
    exact ⟨⟨x, hx⟩, Prod.ext (Subtype.ext hs) (Subtype.ext ht)⟩
  · rintro ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change x.val * t * s + -(x.val * s) * t = 0
    rw [neg_mul, mul_right_comm, add_neg_cancel]

include P in
theorem rank_zero : finrank K (G 0) = 1 := by
  rw [P.zero, finrank_span_singleton P.one]

theorem rank_pair_zero : finrank K (P.pair 0).range = 2 := by
  let _ := P.finite 0
  rw [LinearMap.finrank_range_of_inj P.pair_zero_injective, finrank_prod, P.rank_zero]

theorem rank_pair (n : ℕ) : finrank K (P.pair (n + 1)).range + finrank K (G n) =
    finrank K (G (n + 1)) + finrank K (G (n + 1)) := by
  let _ := P.finite (n + 1)
  have h := (P.pair (n + 1)).finrank_range_add_finrank_ker
  rw [P.pair_kernel n, LinearMap.finrank_range_of_inj (P.syzygy_injective n), finrank_prod] at h
  exact h

theorem pair_surjective (n : ℕ) (hn : 0 < n) : Function.Surjective (P.pair (n + 1)) := by
  intro w
  obtain ⟨a, ha, b, hb, e⟩ := P.recurrence n hn _ w.property
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext e⟩

include P in
theorem rank_recurrence (n : ℕ) (hn : 0 < n) : finrank K (G (n + 2)) + finrank K (G n) =
    finrank K (G (n + 1)) + finrank K (G (n + 1)) := by
  have h := P.rank_pair n
  rw [LinearMap.range_eq_top.mpr (P.pair_surjective n hn), finrank_top] at h
  exact h

end ExactPencil

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

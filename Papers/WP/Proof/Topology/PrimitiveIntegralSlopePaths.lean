import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The primitive integral slope graph is connected by determinant-one
edges. Euclidean division gives the descent at each positive denominator. -/

set_option autoImplicit false

namespace WP.Topology

/-- An oriented primitive slope in the original integral rank-two lattice. -/
abbrev PrimitiveIntegralSlope := {u : ℤ × ℤ // IsCoprime u.1 u.2}

/-- The two primitive slopes form a unimodular integral basis. -/
def PrimitiveIntegralSlope.Adjacent (u v : PrimitiveIntegralSlope) : Prop :=
  (u.val.1 * v.val.2 - u.val.2 * v.val.1).natAbs = 1

theorem PrimitiveIntegralSlope.adjacent_symm {u v : PrimitiveIntegralSlope}
    (h : u.Adjacent v) : v.Adjacent u := by
  unfold Adjacent at h ⊢
  rw [show v.val.1 * u.val.2 - v.val.2 * u.val.1 =
    -(u.val.1 * v.val.2 - u.val.2 * v.val.1) by ring, Int.natAbs_neg]
  exact h

private def horizontal : PrimitiveIntegralSlope := ⟨(1, 0), ⟨1, 0, by decide⟩⟩

private def vertical : PrimitiveIntegralSlope := ⟨(0, 1), ⟨0, 1, by decide⟩⟩

private theorem path_to_horizontal (u : PrimitiveIntegralSlope) :
    Relation.ReflTransGen PrimitiveIntegralSlope.Adjacent u horizontal := by
  let n := u.val.2.natAbs
  have go (m : ℕ) :
      ∀ x : PrimitiveIntegralSlope, x.val.2.natAbs = m →
        Relation.ReflTransGen PrimitiveIntegralSlope.Adjacent x horizontal := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hx
      obtain ⟨u, v, hUV⟩ := x.property
      by_cases h0 : x.val.2 = 0
      · have hNum : u * x.val.1 = 1 := by simpa only [h0, mul_zero, add_zero] using hUV
        have hUnit : x.val.1.natAbs = 1 := by
          have hm := congrArg Int.natAbs hNum
          rw [Int.natAbs_mul] at hm
          exact Nat.eq_one_of_dvd_one ⟨u.natAbs,
            by simpa only [Int.natAbs_one, mul_comm] using hm.symm⟩
        have hStep : x.Adjacent vertical := by
          simpa only [PrimitiveIntegralSlope.Adjacent, vertical, mul_one, mul_zero, sub_zero]
            using hUnit
        have hLast : vertical.Adjacent horizontal := by
          change (-1 : ℤ).natAbs = 1
          decide
        exact (Relation.ReflTransGen.single hStep).tail hLast
      · let b := x.val.2
        let a := x.val.1
        let c := u % b
        let d := -(v + a * (u / b))
        have hPrime : a*c - b*d = 1 := by
          have hDiv : c + b * (u / b) = u := Int.emod_add_mul_ediv u b
          calc
            a * c - b * d = a * (c + b * (u / b)) + b * v := by dsimp [d]; ring
            _ = 1 := by rw [hDiv]; simpa only [a, b, mul_comm] using hUV
        let y : PrimitiveIntegralSlope := ⟨(d,c), ⟨-b,a,by linarith only [hPrime]⟩⟩
        have hStep : x.Adjacent y := by
          change (a*c-b*d).natAbs = 1
          rw [hPrime]
          rfl
        have hSmall : y.val.2.natAbs < m := by
          have hLt : c < (b.natAbs : ℤ) := Int.emod_lt u h0
          have hc : 0 ≤ c := Int.emod_nonneg u h0
          rw [← Int.natAbs_of_nonneg hc] at hLt
          exact_mod_cast (show (c.natAbs : ℤ) < (m : ℤ) from by simpa only [b, hx] using hLt)
        exact (Relation.ReflTransGen.single hStep).trans (ih _ hSmall y rfl)
  exact go n u rfl

private theorem reverse_path {u v : PrimitiveIntegralSlope}
    (h : Relation.ReflTransGen PrimitiveIntegralSlope.Adjacent u v) :
    Relation.ReflTransGen PrimitiveIntegralSlope.Adjacent v u := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih =>
    exact (Relation.ReflTransGen.single (PrimitiveIntegralSlope.adjacent_symm hStep)).trans ih

/-- Any two primitive integral slopes are joined by a finite sequence of
unimodular changes, including either choice of primitive orientation. -/
theorem primitive_integral_slope_paths_connected (u v : PrimitiveIntegralSlope) :
    Relation.ReflTransGen PrimitiveIntegralSlope.Adjacent u v := by
  exact (path_to_horizontal u).trans (reverse_path (path_to_horizontal v))

end WP.Topology

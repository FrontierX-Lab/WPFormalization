import Papers.WP.Proof.Local.ConformalWitness.ActualCrossing.ActualPrimitiveCrossing
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.RootedGeodesics

/-- Reduction to an actual fundamental interval preserves every value of
an arbitrary periodic curve, including negative phase and arbitrary powers. -/
theorem periodic_toIcoMod {X : Type*} {f : ℝ → X} {P : ℝ}
    (hp : 0 < P) (hf : Function.Periodic f P) (x : ℝ) :
    f (toIcoMod hp 0 x) = f x := by
  obtain ⟨_, n, hn⟩ := (toIcoMod_eq_iff hp).mp (rfl : toIcoMod hp 0 x = _)
  calc
    f (toIcoMod hp 0 x) = f (toIcoMod hp 0 x + n • P) := (hf.zsmul n _).symm
    _ = f x := congrArg f hn.symm

/-- Exact complete real-parameter fibers, obtained from actual injectivity
on ONE fundamental interval rather than an assumed embedding of each phase. -/
theorem periodic_eq_iff {X : Type*} {f : ℝ → X} {P : ℝ}
    (hp : 0 < P) (hf : Function.Periodic f P)
    (hi : InjOn f (Ico 0 P)) (x y : ℝ) :
    f x = f y ↔ ∃ n : ℤ, y = x + n * P := by
  constructor
  · intro hxy
    have hx := toIcoMod_mem_Ico hp 0 x
    have hy := toIcoMod_mem_Ico hp 0 y
    have hmod : toIcoMod hp 0 x = toIcoMod hp 0 y := by
      apply hi (by simpa only [zero_add] using hx) (by simpa only [zero_add] using hy)
      rw [periodic_toIcoMod hp hf, periodic_toIcoMod hp hf, hxy]
    obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hp).mp hmod
    refine ⟨n, ?_⟩
    simpa only [zsmul_eq_mul, add_comm] using (eq_add_of_sub_eq hn)
  · rintro ⟨n, rfl⟩
    exact (hf.int_mul n x).symm

/-- Every real phase has exactly the original endpoint identification on
its CLOSED fundamental interval; no affine Klein parameter is presumed. -/
theorem periodic_shift_closed_fibers {X : Type*} {f : ℝ → X} {P : ℝ}
    (hp : 0 < P) (hf : Function.Periodic f P) (hi : InjOn f (Ico 0 P))
    (s x y : ℝ) (hx : x ∈ Icc 0 P) (hy : y ∈ Icc 0 P)
    (he : f (s + x) = f (s + y)) :
    x = y ∨ (x = 0 ∧ y = P) ∨ (x = P ∧ y = 0) := by
  obtain ⟨n, hn⟩ := (periodic_eq_iff hp hf hi _ _).mp he
  have heq : y - x = (n : ℝ) * P := by linarith
  have hnlow : (-1 : ℝ) ≤ n := (mul_le_mul_iff_left₀ hp).mp (by nlinarith [hx.2, hy.1])
  have hnhigh : (n : ℝ) ≤ 1 := (mul_le_mul_iff_left₀ hp).mp (by nlinarith [hx.1, hy.2])
  have hnlow' : (-1 : ℤ) ≤ n := by exact_mod_cast hnlow
  have hnhigh' : n ≤ (1 : ℤ) := by exact_mod_cast hnhigh
  have hncase : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hncase with hncase | hncase | hncase
  · right; right
    have heq' : y - x = -P := by simpa only [hncase, Int.cast_neg, Int.cast_one, neg_one_mul] using heq
    constructor <;> linarith [hx.2, hy.1]
  · left
    have heq' : y - x = 0 := by simpa only [hncase, Int.cast_zero, zero_mul] using heq
    linarith
  · right; left
    have heq' : y - x = P := by simpa only [hncase, Int.cast_one, one_mul] using heq
    constructor <;> linarith [hx.1, hy.2]

end WP.V5.Local.ConformalWitness.RootedGeodesics

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedSeparating

/-! The first actual DVV right-hand side uses only elliptic normalization data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


open Finset

theorem unstable_one (d : ℤ) : geometricPsi 0 [d] = 0 :=
  geometricPsi_vanish _ _ (.inl (by norm_num [WP.Stable]))

theorem unstable_two (a b : ℤ) : geometricPsi 0 [a,b] = 0 :=
  geometricPsi_vanish _ _ (.inl (by norm_num [WP.Stable]))

theorem elliptic_low (d : ℤ) (hd : d ≠ 1) : geometricPsi 1 [d] = 0 := by
  apply geometricPsi_vanish
  right
  right
  simpa using hd

theorem elliptic_head : geometricPsi 1 [0,2] = 1/24 := elliptic_one 1

theorem elliptic_end : geometricPsi 1 [2,0] = 1/24 :=
  (geometricPsi_symmetry _ _ _ (List.Perm.swap _ _ _)).trans elliptic_head

theorem elliptic_double : geometricPsi 1 [1,1] = 1/24 := by
  rw [geometricPsi_dilaton _ _ (by decide), geometricPsi_base_one]
  norm_num

theorem dvv_four : WP.dvvRHS geometricPsi 2 4 [] = 105/128 := by
  have h₀ := elliptic_low 0 (by decide)
  have h₂ := elliptic_low 2 (by decide)
  norm_num [WP.dvvRHS, WP.weighted, WP.doubleWeight, WP.selected, Finset.sum_range_succ,
    WP.oddFactorial, unstable_one, elliptic_head, elliptic_end, elliptic_double, h₀, h₂,
    geometricPsi_base_one]


theorem dvv_pair : WP.dvvRHS geometricPsi 2 2 [3] =
    6615 * geometricPsi 2 [4] + 35/16 := by
  have h₀ := elliptic_low 0 (by decide)
  have h₃ : geometricPsi 1 [0,0,3] = 1/24 := elliptic_one 2
  have hp : ({0} : Finset ℕ).powerset = {∅,{0}} := by decide
  norm_num [WP.dvvRHS, WP.weighted, WP.doubleWeight, WP.selected, Finset.sum_range_succ,
    WP.oddFactorial, unstable_one, unstable_two, h₀, h₃, hp]
  ring

theorem elliptic_two_pair : geometricPsi 1 [0,0,2,2] = 1/6 := by
  change ellipticPair 2 = _
  rw [pair_value]
  norm_num

theorem dvv_triple : WP.dvvRHS geometricPsi 2 2 [2,2] =
    15750 * geometricPsi 2 [2,3] + 1225/64 := by
  have h₀ := elliptic_low 0 (by decide)
  have hz : geometricPsi 0 [0,2,2] = 0 := geometricPsi_vanish _ _ (.inr (.inr (by decide)))
  have hp : (range 2).powerset = {∅,{0},{1},{0,1}} := by decide
  have hp' (f : Finset ℕ → ℝ) :
      ∑ I ∈ (range 2).powerset, f I = f ∅ + (f {0} + (f {1} + f {0,1})) := by
    rw [hp, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
  have he : geometricPsi 2 [3,2] = geometricPsi 2 [2,3] :=
    geometricPsi_symmetry _ _ _ (List.Perm.swap _ _ _)
  simp only [WP.dvvRHS, List.length_cons, List.length_nil, hp']
  norm_num [WP.weighted, WP.doubleWeight, WP.selected, Finset.sum_range_succ,
    WP.oddFactorial, unstable_one, unstable_two, h₀, hz, elliptic_two_pair, he,
    elliptic_head, List.range_succ]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

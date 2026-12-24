import Papers.WP.Proof.Geometry.PeriodicCutoffs.Weight

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.PeriodicPartition

/-- Every translate outside the two actual neighboring indices is zero
on a closed fundamental period. -/
theorem translated_zero_off_two_terms
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hleft : ∀ u : ℝ, u ≤ -L → f u = 0)
    (hright : ∀ u : ℝ, L ≤ u → f u = 0)
    (u : ℝ) (hu : u ∈ Icc 0 L) (k : ℤ) (hk : k ∉ ({0,-1} : Finset ℤ)) :
    f (u+k*L) = 0 := by
  have hk0 : k ≠ 0 ∧ k ≠ -1 := by simpa using hk
  have hcases : k ≤ -2 ∨ 1 ≤ k := by omega
  rcases hcases with h | h
  · apply hleft
    have h' : (k : ℝ) ≤ -2 := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right h' hL.le
    linarith [hu.2]
  · apply hright
    have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right h' hL.le
    linarith [hu.1]

/-- A proved finite localization of integer translates. -/
theorem translated_tsum_two_terms
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hleft : ∀ u : ℝ, u ≤ -L → f u = 0)
    (hright : ∀ u : ℝ, L ≤ u → f u = 0)
    (u : ℝ) (hu : u ∈ Icc 0 L) :
    (∑' k : ℤ, f (u+k*L)) = f u + f (u-L) := by
  rw [tsum_eq_sum (translated_zero_off_two_terms f L hL hleft hright u hu)]
  simp [sub_eq_add_neg]

/-- The translated family really is summable; a zero tsum below is not the
default value of a divergent series. In fact at most two terms are nonzero. -/
theorem translated_summable
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hleft : ∀ u : ℝ, u ≤ -L → f u = 0)
    (hright : ∀ u : ℝ, L ≤ u → f u = 0) (u : ℝ) :
    Summable (fun k : ℤ => f (u+k*L)) := by
  let m : ℤ := Int.floor (u/L)
  let v : ℝ := u-m*L
  have hm0 : (m : ℝ) ≤ u/L := Int.floor_le _
  have hm1 : u/L < (m : ℝ)+1 := Int.lt_floor_add_one _
  have hv : v ∈ Icc 0 L := by
    dsimp [v]
    constructor
    · have h := (le_div_iff₀ hL).mp hm0
      linarith
    · have h := (div_lt_iff₀ hL).mp hm1
      nlinarith
  apply summable_of_ne_finset_zero (s := ({-m, -m-1} : Finset ℤ))
  intro k hk
  have hk' : k+m ∉ ({0,-1} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk ⊢
    omega
  have he : u+k*L = v+((k+m : ℤ) : ℝ)*L := by
    dsimp [v]
    push_cast
    ring
  rw [he]
  exact translated_zero_off_two_terms f L hL hleft hright v hv (k+m) hk'

/-- Exact reindexing by an integer multiple of the ORIGINAL period. -/
theorem translated_tsum_shift (f : ℝ → ℝ) (L u : ℝ) (m : ℤ) :
    (∑' k : ℤ, f (u+(k+m)*L)) = ∑' k : ℤ, f (u+k*L) := by
  simpa only [Equiv.coe_addRight, Int.cast_add] using
    (Equiv.addRight m).tsum_eq (fun k : ℤ => f (u+k*L))

/-- A generic proved finite-support telescoping identity; the concrete
weights and their derivatives are instantiated by separate proved clauses. -/
theorem translated_tsum_constant_of_two_terms
    (f : ℝ → ℝ) (L A : ℝ) (hL : 0 < L)
    (hleft : ∀ u : ℝ, u ≤ -L → f u = 0)
    (hright : ∀ u : ℝ, L ≤ u → f u = 0)
    (hpair : ∀ u ∈ Icc 0 L, f u + f (u-L) = A) (u : ℝ) :
    (∑' k : ℤ, f (u+k*L)) = A := by
  let m : ℤ := Int.floor (u/L)
  let v : ℝ := u-m*L
  have hm0 : (m : ℝ) ≤ u/L := Int.floor_le _
  have hm1 : u/L < (m : ℝ)+1 := Int.lt_floor_add_one _
  have hv : v ∈ Icc 0 L := by
    dsimp [v]
    constructor
    · have h := (le_div_iff₀ hL).mp hm0
      linarith
    · have h := (div_lt_iff₀ hL).mp hm1
      nlinarith
  calc
    _ = ∑' k : ℤ, f (v+(k+m)*L) := by
      apply tsum_congr
      intro k
      congr 1
      dsimp [v]
      ring
    _ = ∑' k : ℤ, f (v+k*L) := translated_tsum_shift _ _ _ m
    _ = f v + f (v-L) := translated_tsum_two_terms f L hL hleft hright v hv
    _ = A := hpair v hv

/-- Exact periodization for the concrete smooth compact weight.
There is no partition-sum hypothesis. -/
theorem actual_periodWeight_periodization (L : ℝ) (hL : 0 < L) (u : ℝ) :
    (∑' k : ℤ, periodWeight L (u+k*L)) = 1 :=
  translated_tsum_constant_of_two_terms (periodWeight L) L 1 hL
    (fun s hs => periodWeight_zero_left L s hL hs)
    (fun s hs => periodWeight_zero_right L s hL hs)
    (fun s hs => periodWeight_two_terms L s hL hs) u

end WP.V5.Stage1.PeriodicPartition

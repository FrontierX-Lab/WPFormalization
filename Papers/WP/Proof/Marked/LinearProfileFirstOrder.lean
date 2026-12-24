import Papers.WP.Proof.Marked.LinearProfileAdjacent
import Papers.WP.Proof.Marked.SingleMarkingProfile

/-! The original all-degree profile in a LINEAR marking window. The
second adjacent scale is summed first and absorbed only when the true
path weight x=D(D+p+1)/h is small. Invalid tuples retain their zero value. -/
noncomputable section
namespace WP
open Set

lemma profile_path_of_monotone_budget (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p)
    (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (f : ℕ → ℝ) (hf : Monotone f)
    (hstep : ∀ k : ℕ, ∀ e : List ℕ, (k :: e).length = p →
      profile P g (k :: e) Y - profile P g ((k + 1) :: e) Y ≤ f (k :: e).sum) :
    ∀ d : List ℕ, d.length = p →
      0 ≤ 1 - profile P g d Y ∧ 1 - profile P g d Y ≤ (d.sum : ℝ) * f d.sum := by
  have hbound : ∀ n : ℕ, ∀ d : List ℕ, d.sum = n → d.length = p →
      1 - profile P g d Y ≤ (d.sum : ℝ) * f d.sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d hd hlen
      by_cases hz : d.sum = 0
      · have he : d = List.replicate d.length 0 :=
          List.eq_replicate_of_mem (List.sum_eq_zero_iff_forall_eq_nat.mp hz)
        rw [he, hlen, profile_replicate_zero P g p hp hs Y hY]
        simp
      · obtain ⟨a, ha, hapos⟩ := List.sum_pos_iff_exists_pos_nat.mp (Nat.pos_of_ne_zero hz)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hapos)
        obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
        let e := l ++ k :: r
        have helen : e.length = p := by
          simpa only [e, List.length_append, List.length_cons] using hlen
        have hes : e.sum < n := by
          simp only [e, List.sum_append, List.sum_cons] at hd ⊢
          omega
        have hprev := ih e.sum hes e rfl helen
        have hperm₀ : e.Perm (k :: (l ++ r)) := List.perm_middle
        have hperm₁ : (l ++ (k + 1) :: r).Perm ((k + 1) :: (l ++ r)) := List.perm_middle
        have hlen' : (k :: (l ++ r)).length = p := by
          simpa using hperm₀.length_eq.symm.trans helen
        have hinc := hstep k (l ++ r) hlen'
        rw [← profile_perm P g hperm₀ Y, ← profile_perm P g hperm₁ Y] at hinc
        have hsum : (l ++ (k + 1) :: r).sum = e.sum + 1 := by
          simp only [e, List.sum_append, List.sum_cons]
          omega
        have hsume : (k :: (l ++ r)).sum = e.sum := hperm₀.sum_eq.symm
        rw [hsume] at hinc
        rw [hsum, Nat.cast_add, Nat.cast_one]
        calc
          _ = (1 - profile P g e Y) +
              (profile P g e Y - profile P g (l ++ (k + 1) :: r) Y) := by ring
          _ ≤ (e.sum : ℝ) * f e.sum + f e.sum := add_le_add hprev hinc
          _ = ((e.sum : ℝ) + 1) * f e.sum := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hf (by omega)) (by positivity)
  intro d hd
  refine ⟨?_, hbound d.sum d rfl hd⟩
  exact sub_nonneg.mpr (normalized_profile_bounds P g d (by rwa [hd]) (by rwa [hd]) Y hY).2

namespace Analysis
lemma two_scale_profile_budget_absorption (D p h : ℝ) (hD : 1 ≤ D) (hp : 0 ≤ p)
    (hh : 0 < h) (hx : D * (D + p + 1) / h ≤ 1) :
    D * ((D + p + 1) / h + (D + 1) * (p + 2) ^ 2 / h ^ 2) ≤
      3 * (D * (D + p + 1) / h) := by
  have hx' := (div_le_iff₀ hh).mp hx
  have hsize : (p + 2) ^ 2 ≤ (D + p + 1) ^ 2 := by nlinarith
  have he₁ := mul_le_mul_of_nonneg_left hsize (show 0 ≤ D + 1 by linarith)
  have he₂ := mul_le_mul_of_nonneg_right (show D + 1 ≤ 2 * D by linarith)
    (sq_nonneg (D + p + 1))
  have he₃ := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2 * (D + p + 1) by linarith)
  have hb : (D + 1) * (p + 2) ^ 2 ≤ 2 * (D + p + 1) * h := by
    nlinarith only [he₁, he₂, he₃]
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ D by linarith)
  calc
    _ = (D * ((D + p + 1) * h + (D + 1) * (p + 2) ^ 2)) / h ^ 2 := by
      field_simp
    _ ≤ (3 * D * (D + p + 1) * h) / h ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg h)
      nlinarith only [hb']
    _ = _ := by field_simp
end Analysis

/-- The NEW all-degree first-order estimate, on the SAME actual profile.
Its constant is uniform over the linear marking window and closed Y. -/
theorem profile_linear_markings_first_order (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ g p : ℕ,
      1 ≤ p → Stable g p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ Y ∈ Icc (0 : ℝ) y₀, ∀ d : List ℕ, d.length = p →
        0 ≤ 1 - profile P g d Y ∧
        1 - profile P g d Y ≤ min 1
          (C * (d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ)) := by
  obtain ⟨η, Ca, hη, hηq, hCa, hadj⟩ := profile_adjacent_linear_markings_bound P
  obtain ⟨Co, hCo, hOne⟩ := quadratic_profile_one_proof P
  let C : ℝ := 3 * Ca + 4 * Co + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨η, C, hη, by linarith, hC, ?_⟩
  intro g p hp hs hpη Y hY d hd
  have hh : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold Stable complexity at *; omega)
  have hg2 : 2 ≤ g := by
    by_contra hg
    have he : (complexity g p : ℝ) ≤ p := by
      exact_mod_cast (show complexity g p ≤ p by unfold complexity; omega)
    have he' := mul_le_mul_of_nonneg_right hηq hh.le
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith only [he, he', hpη, hpR]
  have hg : 0 < g := by omega
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg
  have hcomp : (complexity g p : ℝ) ≤ 4 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηq hh.le
    have heq : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    nlinarith only [hpη, he, heq]
  have hb := normalized_profile_bounds P g d (by rwa [hd]) (by rwa [hd]) Y hY
  have hnonneg : 0 ≤ 1 - profile P g d Y := sub_nonneg.mpr hb.2
  refine ⟨hnonneg, le_min ?_ ?_⟩
  · change 1 - normalized P g d Y / normalized P g (List.replicate d.length 0) Y ≤ 1
    linarith only [hb.1]
  by_cases hp1 : p = 1
  · rcases hp1 with rfl
    have he := (hOne g (by omega) d hd Y hY).2
    apply he.trans
    apply (div_le_div_iff₀ hgp hh).mpr
    norm_num only [Nat.cast_one]
    have he' := mul_le_mul_of_nonneg_left hcomp
      (show 0 ≤ Co * (d.sum : ℝ) * (d.sum + 1) by positivity)
    have hc : 4 * Co ≤ C := by dsimp [C]; linarith
    have hc' := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ (d.sum : ℝ) * (d.sum + 1) * (g : ℝ) by positivity)
    have he'' := mul_nonneg hC.le (show 0 ≤ (d.sum : ℝ) * (g : ℝ) by positivity)
    nlinarith only [he', hc', he'']
  · have hp2 : 2 ≤ p := by omega
    let f : ℕ → ℝ := fun n => Ca * (((n : ℝ) + p + 1) / (complexity g p : ℝ) +
      ((n : ℝ) + 1) * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2)
    have hf : Monotone f := by
      intro m n hmn
      have he : (m : ℝ) ≤ n := by exact_mod_cast hmn
      dsimp [f]
      gcongr
    have hpath := (profile_path_of_monotone_budget P g p hp hs Y hY f hf
      (fun k e he => hadj g p hg2 hp2 hpη k e he Y hY) d hd).2
    by_cases hx : 1 ≤ (d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ)
    · have hc : 1 ≤ C := by dsimp [C]; linarith
      have hraw : 1 - profile P g d Y ≤ 1 := by
        change 1 - normalized P g d Y / normalized P g (List.replicate d.length 0) Y ≤ 1
        linarith only [hb.1]
      have hm := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ C)
      have hm' : 1 ≤ C * ((d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ)) := by
        linarith
      apply hraw.trans
      simpa only [mul_div_assoc, mul_assoc] using hm'
    · by_cases hD : d.sum = 0
      · simpa only [hD, Nat.cast_zero, zero_mul, mul_zero, zero_div] using hpath
      · have hDR : (1 : ℝ) ≤ d.sum := by exact_mod_cast (show 1 ≤ d.sum by omega)
        have hnum := Analysis.two_scale_profile_budget_absorption (d.sum : ℝ) p
          (complexity g p) hDR (Nat.cast_nonneg _) hh (le_of_lt (lt_of_not_ge hx))
        have hm := mul_le_mul_of_nonneg_left hnum hCa.le
        have hc : 3 * Ca ≤ C := by dsimp [C]; linarith
        have hc' := mul_le_mul_of_nonneg_right hc
          (show 0 ≤ (d.sum : ℝ) * (d.sum + p + 1) / (complexity g p : ℝ) by positivity)
        dsimp [f] at hpath
        calc
          _ ≤ (d.sum : ℝ) * (Ca * (((d.sum : ℝ) + p + 1) / (complexity g p : ℝ) +
              ((d.sum : ℝ) + 1) * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2)) := hpath
          _ = Ca * ((d.sum : ℝ) * (((d.sum : ℝ) + p + 1) / (complexity g p : ℝ) +
              ((d.sum : ℝ) + 1) * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2)) := by ring
          _ ≤ Ca * (3 * ((d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ))) := hm
          _ = (3 * Ca) * ((d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ)) := by ring
          _ ≤ C * ((d.sum : ℝ) * ((d.sum : ℝ) + p + 1) / (complexity g p : ℝ)) := hc'
          _ = _ := by ring
end WP

import Papers.WP.Proof.Marked.LinearMarkingLogGrowth
import Papers.WP.Proof.Marked.GrowingMacroscopic

/-! Macroscopic sectors of the ORIGINAL S/T sums in a genuinely linear
marking window. Exact Gamma-pair decay and the new linear log estimate
control the three amplitudes; all label subsets and genera are counted. -/
noncomputable section
namespace WP
open Set

lemma marked_split_macroscopic_decay_linear (P : PsiTheory) (c N : ℕ)
    (hc : c = 1 ∨ c = 2) (hN : 2 ≤ N) :
    ∃ η C α : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ 0 < α ∧ ∃ G : ℕ,
      ∀ g ≥ G, ∀ p : ℕ, 2 ≤ p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ j : ℕ, g / N < j → 2 * j ≤ g →
      ∀ s ∈ Finset.range (p - c + 1), ∀ Y ∈ Icc (0 : ℝ) y₀,
        W P j (s + c) Y * W P (g - j) (p - s) Y / W P g p Y ≤
          C * Real.exp (-α * (g : ℝ)) := by
  have hNpos : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let α : ℝ := Real.log 2 / (4 * (N : ℝ))
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨η₀, hη₀, hη₀one, H, hgrowth⟩ := W_linear_markings_log_small P α hα
  obtain ⟨B, hB, hA⟩ := A_log_uniform_upper
  obtain ⟨J, hJ⟩ := exists_nat_ge (4 / η₀)
  let η : ℝ := min (1 / 4) (η₀ / (8 * N))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηquarter : η ≤ 1 / 4 := min_le_left _ _
  have hηscale : η * (8 * N) ≤ η₀ :=
    (le_div_iff₀ (by positivity : 0 < 8 * (N : ℝ))).mp (min_le_right _ _)
  have hηle : η ≤ η₀ := by nlinarith
  refine ⟨η, Real.exp B, α, hη, by linarith, Real.exp_pos _, hα,
    N * (H + J + 2) + 2 * H + 4, ?_⟩
  intro g hg p hp hpη j hj hjhalf s hs Y hY
  have hg4 : 4 ≤ g := by nlinarith
  have hcut : H + J + 2 ≤ g / N := (Nat.le_div_iff_mul_le hNpos).mpr (by nlinarith)
  have hjH : H ≤ j := by omega
  have hjJ : J ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  have hlargeH : H ≤ g - j := by omega
  have hlargeJ : J ≤ g - j := by omega
  have hgH : H ≤ g := by omega
  have hs0 := Finset.mem_range.mp hs
  have hsp : s < p := by rcases hc with rfl | rfl <;> omega
  have hq₁ : 1 ≤ s + c := by rcases hc with rfl | rfl <;> omega
  have hq₂ : 1 ≤ p - s := by omega
  have hst : Stable g p := by unfold Stable; omega
  have hcomp : (complexity g p : ℝ) ≤ 4 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηquarter (Nat.cast_nonneg (complexity g p))
    have heq : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    nlinarith only [hpη, he, heq]
  have hNj : (g : ℝ) ≤ (j : ℝ) * N := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hNpos).mp hj).le
  have hscale₁ : (complexity g p : ℝ) ≤ (4 * N) * (complexity j (s + c) : ℝ) := by
    have hjc : (j : ℝ) ≤ complexity j (s + c) := by exact_mod_cast (show j ≤ complexity j (s + c)
        by unfold complexity; omega)
    have he := mul_le_mul_of_nonneg_left hjc (show 0 ≤ 4 * (N : ℝ) by positivity)
    nlinarith only [hcomp, hNj, he]
  have hscale₂ : (complexity g p : ℝ) ≤ (4 * N) * (complexity (g - j) (p - s) : ℝ) := by
    have hgc : (g : ℝ) ≤ 2 * (complexity (g - j) (p - s) : ℝ) := by
      exact_mod_cast (show g ≤ 2 * complexity (g - j) (p - s) by unfold complexity; omega)
    have hc0 : (0 : ℝ) ≤ complexity (g - j) (p - s) := Nat.cast_nonneg _
    nlinarith only [hcomp, hgc, hNr, hc0]
  have hhalf₁ : (p : ℝ) ≤ (η₀ / 2) * (complexity j (s + c) : ℝ) := by
    have he := mul_le_mul_of_nonneg_left hscale₁ hη.le
    have he' := mul_le_mul_of_nonneg_right hηscale (Nat.cast_nonneg (complexity j (s + c)))
    nlinarith only [hpη, he, he']
  have hhalf₂ : (p : ℝ) ≤ (η₀ / 2) * (complexity (g - j) (p - s) : ℝ) := by
    have he := mul_le_mul_of_nonneg_left hscale₂ hη.le
    have he' := mul_le_mul_of_nonneg_right hηscale (Nat.cast_nonneg (complexity (g - j) (p - s)))
    nlinarith only [hpη, he, he']
  have hJprod : 4 ≤ η₀ * (J : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hη₀).mp hJ
  have hchild₁ : 2 ≤ (η₀ / 2) * (complexity j (s + c) : ℝ) := by
    have hci : J ≤ complexity j (s + c) := by unfold complexity; omega
    have he := mul_le_mul_of_nonneg_left (show (J : ℝ) ≤ complexity j (s + c) by exact_mod_cast
        hci) hη₀.le
    linarith
  have hpc₁ : ((s + c : ℕ) : ℝ) ≤ η₀ * (complexity j (s + c) : ℝ) := by
    have he : ((s + c : ℕ) : ℝ) ≤ (p : ℝ) + 2 := by
      exact_mod_cast (show s + c ≤ p + 2 by rcases hc with rfl | rfl <;> omega)
    linarith
  have hpc₂ : ((p - s : ℕ) : ℝ) ≤ η₀ * (complexity (g - j) (p - s) : ℝ) := by
    have he : ((p - s : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p s
    have hci : (0 : ℝ) ≤ complexity (g - j) (p - s) := Nat.cast_nonneg _
    nlinarith only [he, hhalf₂, mul_nonneg hη₀.le hci]
  have hpc : (p : ℝ) ≤ η₀ * (complexity g p : ℝ) := hpη.trans
    (mul_le_mul_of_nonneg_right hηle (Nat.cast_nonneg _))
  have he₁ := hgrowth j hjH (s + c) hq₁ hpc₁ Y hY
  have he₂ := hgrowth (g - j) hlargeH (p - s) hq₂ hpc₂ Y hY
  have he := hgrowth g hgH p (by omega) hpc Y hY
  have hl := marked_split_log_ratio_upper P g p j s c hg4 hp hj2 hjhalf hsp hc Y hY B α hB (hA Y
      hY) he₁ he₂ he
  have hα4 : α * (4 * (N : ℝ)) = Real.log 2 := by dsimp [α]; field_simp
  have hjDecay : 4 * α * (g : ℝ) ≤ (j : ℝ) * Real.log 2 := by
    calc
      _ ≤ 4 * α * ((j : ℝ) * N) := mul_le_mul_of_nonneg_left hNj (by positivity)
      _ = _ := by rw [← hα4]; ring
  have hl' : Real.log (W P j (s + c) Y * W P (g - j) (p - s) Y / W P g p Y) ≤ B - α * (g : ℝ) :=
    hl.trans (by nlinarith [show 0 ≤ α * (g : ℝ) by positivity])
  have hW₁ := W_pos P j (s + c) hq₁ (by unfold Stable; omega) Y hY
  have hW₂ := W_pos P (g - j) (p - s) hq₂ (by unfold Stable; omega) Y hY
  have hW := W_pos P g p (by omega) hst Y hY
  calc
    _ = Real.exp (Real.log (W P j (s + c) Y * W P (g - j) (p - s) Y / W P g p Y)) :=
      (Real.exp_log (div_pos (mul_pos hW₁ hW₂) hW)).symm
    _ ≤ Real.exp (B - α * (g : ℝ)) := Real.exp_le_exp.mpr hl'
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

namespace Analysis
lemma linear_marking_count_exp_absorption (α : ℝ) (hα : 0 < α)
    (g p : ℕ) (hg : 1 ≤ g) (hp : (p : ℝ) * Real.log 2 ≤ (α / 4) * g) :
    ((g : ℝ) + 1) * (2 : ℝ) ^ p * Real.exp (-α * g) ≤
      (12 / (α / 4) ^ 3) * Real.exp (-(α / 2) * g) := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hpoly := linear_times_exp_decay_bound (α / 4) (by positivity) g hg
  have hpoly' : ((g : ℝ) + 1) * Real.exp (-(α / 4) * g) ≤ 12 / (α / 4) ^ 3 := by
    apply hpoly.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [sq_nonneg ((g : ℝ) - 1), show 0 < (α / 4) ^ 3 by positivity]
  have htwo : (2 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = (((g : ℝ) + 1) * Real.exp (-(α / 4) * g)) *
        Real.exp ((p : ℝ) * Real.log 2 - (3 * α / 4) * g) := by
      have hex : Real.exp (-α * (g : ℝ)) =
          Real.exp (-(α / 4) * g) * Real.exp (-(3 * α / 4) * g) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hex' : Real.exp ((p : ℝ) * Real.log 2 - (3 * α / 4) * g) =
          Real.exp ((p : ℝ) * Real.log 2) * Real.exp (-(3 * α / 4) * g) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [htwo, hex, hex']
      ring
    _ ≤ (12 / (α / 4) ^ 3) * Real.exp (-(α / 2) * g) := by
      apply mul_le_mul hpoly'
      · exact Real.exp_le_exp.mpr (by linarith)
      · positivity
      · positivity
end Analysis

lemma markedSplitMacroscopic_exponential_linear (P : PsiTheory) (c N : ℕ)
    (hc : c = 1 ∨ c = 2) (hN : 2 ≤ N) :
    ∃ η C α : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ 0 < α ∧ ∃ G : ℕ,
      ∀ g ≥ G, ∀ p : ℕ, 2 ≤ p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
        markedSplitMacroscopic P g p c N Y ≤ C * Real.exp (-α * (complexity g p : ℝ)) := by
  obtain ⟨η₀, C, α, hη₀, hη₀one, hC, hα, G, hpoint⟩ :=
    marked_split_macroscopic_decay_linear P c N hc hN
  let η := min η₀ (min (1 / 4) (α / (16 * Real.log 2)))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη₀le : η ≤ η₀ := min_le_left _ _
  have hηq : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηα : 16 * η * Real.log 2 ≤ α := by
    have het : η ≤ α / (16 * Real.log 2) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have he := (le_div_iff₀ (by positivity : 0 < 16 * Real.log 2)).mp het
    nlinarith
  refine ⟨η, C * (12 / (α / 4) ^ 3), α / 8, hη, by linarith,
    by positivity, by positivity, max G 4, ?_⟩
  intro g hg p hp hpη Y hY
  have hgG : G ≤ g := (le_max_left _ _).trans hg
  have hg4 : 4 ≤ g := (le_max_right _ _).trans hg
  have hcomp : (complexity g p : ℝ) ≤ 4 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηq (Nat.cast_nonneg (complexity g p))
    have heq : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    nlinarith only [hpη, he, heq]
  have hpold : (p : ℝ) ≤ η₀ * (complexity g p : ℝ) := hpη.trans
    (mul_le_mul_of_nonneg_right hη₀le (Nat.cast_nonneg _))
  have hplog : (p : ℝ) * Real.log 2 ≤ (α / 4) * g := by
    have he := mul_le_mul_of_nonneg_left hcomp hη.le
    have he' := mul_le_mul_of_nonneg_right (hpη.trans he) hlog.le
    have he'' := mul_le_mul_of_nonneg_right hηα (Nat.cast_nonneg g)
    nlinarith only [he', he'']
  have hchoose : (∑ s ∈ Finset.range (p - c + 1), (Nat.choose (p - c) s : ℝ)) = (2 : ℝ) ^ (p - c)
      := by
    exact_mod_cast Nat.sum_range_choose (p - c)
  have hinner (j : ℕ) (hj : g / N < j ∧ 2 * j ≤ g) :
      (∑ s ∈ Finset.range (p - c + 1), markedSplitTerm P g p c j s Y) ≤
        (2 : ℝ) ^ (p - c) * C * Real.exp (-α * (g : ℝ)) := by
    calc
      _ ≤ ∑ s ∈ Finset.range (p - c + 1), (Nat.choose (p - c) s : ℝ) * (C * Real.exp (-α * (g :
          ℝ))) := by
        apply Finset.sum_le_sum
        intro s hs
        simpa only [markedSplitTerm, mul_assoc, div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left (hpoint g hgG p hp hpold j hj.1 hj.2 s hs Y hY)
              (Nat.cast_nonneg (Nat.choose (p - c) s))
      _ = _ := by rw [← Finset.sum_mul, hchoose]; ring
  have hmass : markedSplitMacroscopic P g p c N Y ≤
      (2 : ℝ) ^ (p - c) * C * (((g : ℝ) + 1) * Real.exp (-α * (g : ℝ))) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (g + 1), (2 : ℝ) ^ (p - c) * C * Real.exp (-α * (g : ℝ)) := by
        unfold markedSplitMacroscopic
        apply Finset.sum_le_sum
        intro j hj
        by_cases hi : g / N < j ∧ 2 * j ≤ g
        · simpa only [ite_eq_left hi] using hinner j hi
        · simp only [ite_eq_right hi]
          positivity
      _ = _ := by simp; ring
  calc
    _ ≤ (2 : ℝ) ^ (p - c) * C * (((g : ℝ) + 1) * Real.exp (-α * (g : ℝ))) := hmass
    _ ≤ (2 : ℝ) ^ p * C * (((g : ℝ) + 1) * Real.exp (-α * (g : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le p c)) hC.le
    _ = C * (((g : ℝ) + 1) * (2 : ℝ) ^ p * Real.exp (-α * (g : ℝ))) := by ring
    _ ≤ C * ((12 / (α / 4) ^ 3) * Real.exp (-(α / 2) * (g : ℝ))) :=
      mul_le_mul_of_nonneg_left (Analysis.linear_marking_count_exp_absorption α hα g p (by omega)
          hplog) hC.le
    _ = (C * (12 / (α / 4) ^ 3)) * Real.exp (-(α / 2) * (g : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hcomp hα.le]))
      (by positivity)

end WP

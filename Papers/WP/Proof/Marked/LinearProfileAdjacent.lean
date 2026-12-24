import Papers.WP.Proof.Marked.LinearTopologyTails
import Papers.WP.Proof.Marked.GrowingProfileChildren

/-! The new linear-window adjacent-degree estimate. The separating mass
keeps its (p+2)^2/h^2 scale; it is NOT replaced by a constant/g estimate. -/
noncomputable section
namespace WP
open Set

lemma separating_linear_markings_bounds (P : PsiTheory) :
    ∃ η D : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < D ∧ ∀ g p : ℕ,
      1 ≤ p → Stable g p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
        separatingS P g p Y ≤ D * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2 ∧
        (2 ≤ p → separatingT P g p Y ≤ D * ((p : ℝ) + 1) / (complexity g p : ℝ)) := by
  obtain ⟨η₀, ρ, C, B, hη₀, _hη₀1, hρ, _hρ1, hC, hB, hS, hT⟩ :=
    topology_tails_linear P
  let η := min (1 / 4) (min η₀ (ρ / 2))
  let D := C * (B ^ 2 + B + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηq : η ≤ 1 / 4 := min_le_left _ _
  have hηold : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hηρ : η ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hC2 : C * B ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hC1 : C * B ≤ D := by dsimp [D]; nlinarith [sq_nonneg B]
  refine ⟨η, D, hη, hηq, hD, ?_⟩
  intro g p hp hs hpη Y hY
  have hpold := hpη.trans (mul_le_mul_of_nonneg_right hηold (Nat.cast_nonneg _))
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hρh : (2 : ℝ) ≤ ρ * (complexity g p : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηρ (Nat.cast_nonneg (complexity g p))
    linarith
  constructor
  · have he := hS g p hp hs hpold 2 (by omega) hρh Y hY
    rw [markedSplitLossTail_stability_minimum P g p 1 (Or.inl rfl) (by omega) Y] at he
    rw [← separatingS_eq_markedSplitConvolution P g p hp Y] at he
    calc
      _ ≤ C * (B * ((p : ℝ) + 2) / (complexity g p : ℝ)) ^ 2 := he
      _ = (C * B ^ 2) * (((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2) := by
        rw [div_pow, mul_pow]
        ring
      _ ≤ D * (((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hC2 (by positivity)
      _ = _ := by ring
  · intro hp2
    have he := hT g p hp2 hs hpold 1 (by omega) (by norm_num; linarith) Y hY
    rw [markedSplitLossTail_stability_minimum P g p 2 (Or.inr rfl) (by omega) Y] at he
    rw [← separatingT_eq_markedSplitConvolution P g p hp2 Y] at he
    norm_num only [Nat.cast_one] at he
    calc
      _ ≤ C * (B * ((p : ℝ) + 1) / (complexity g p : ℝ)) ^ 1 := he
      _ = (C * B) * (((p : ℝ) + 1) / (complexity g p : ℝ)) := by ring
      _ ≤ D * (((p : ℝ) + 1) / (complexity g p : ℝ)) :=
        mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ = _ := by ring

lemma normalizedChildren_two_scale_bound (P : PsiTheory) (g p k l : ℕ) (d : List ℕ)
    (hg : 2 ≤ g) (hp : 2 ≤ p) (hd : (k :: d).length = p)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (C S : ℝ) (hC : 0 ≤ C) (_hS : 0 ≤ S)
    (hmerge : (g : ℝ) * W P g (p - 1) Y ≤ C * W P g p Y)
    (hhandle : (g : ℝ) * W P (g - 1) (p + 1) Y ≤ C * W P g p Y)
    (hsep : separatingS P g p Y ≤ S) :
    (4 : ℝ) ^ g * normalizedChildren P g (k + l) (d.map Int.ofNat) Y / W P g p Y ≤
      4 * C * (((k :: d).sum : ℝ) + p + l + 1) / (g : ℝ) +
        ((k + l + 1 : ℕ) : ℝ) / 2 * S := by
  have hdlen : d.length + 1 = p := by simpa only [List.length_cons] using hd
  have hgp : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hw := W_pos P g p (by omega) (by unfold Stable; omega) Y hY
  have hm : W P g d.length Y / W P g p Y ≤ C / (g : ℝ) := by
    apply (div_le_div_iff₀ hw hgp).mpr
    simpa only [show p - 1 = d.length by omega, mul_comm (g : ℝ)] using hmerge
  have hh : W P (g - 1) (d.length + 2) Y / W P g p Y ≤ C / (g : ℝ) := by
    apply (div_le_div_iff₀ hw hgp).mpr
    simpa only [show p + 1 = d.length + 2 by omega, mul_comm (g : ℝ)] using hhandle
  have hc := normalizedChildren_W_bound P g (k + l) d (by omega) Y hY
  rw [hdlen] at hc
  have hc' : (4 : ℝ) ^ g * normalizedChildren P g (k + l) (d.map Int.ofNat) Y /
      W P g p Y ≤ (2 * (d.sum : ℝ) + d.length) * (W P g d.length Y / W P g p Y) +
        2 * ((k + l + 1 : ℕ) : ℝ) * (W P (g - 1) (d.length + 2) Y / W P g p Y) +
        ((k + l + 1 : ℕ) : ℝ) / 2 * separatingS P g p Y := by
    convert div_le_div_of_nonneg_right hc hw.le using 1
    field_simp
  have hsize : 2 * (d.sum : ℝ) + d.length + 2 * ((k + l + 1 : ℕ) : ℝ) ≤
      4 * (((k :: d).sum : ℝ) + p + l + 1) := by
    have hlen : (d.length : ℝ) + 1 = p := by exact_mod_cast hdlen
    simp only [List.sum_cons, Nat.cast_add, Nat.cast_one]
    nlinarith only [hlen, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d.sum,
      Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) l]
  calc
    _ ≤ (2 * (d.sum : ℝ) + d.length) * (C / (g : ℝ)) +
        2 * ((k + l + 1 : ℕ) : ℝ) * (C / (g : ℝ)) +
        ((k + l + 1 : ℕ) : ℝ) / 2 * S := hc'.trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_left hh (by positivity)))
          (mul_le_mul_of_nonneg_left hsep (by positivity)))
    _ ≤ _ := by
      have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsize hC) hgp.le
      convert add_le_add_right he (((k + l + 1 : ℕ) : ℝ) / 2 * S) using 1 <;> ring

/-- Exact adjacent recursion, retaining BOTH scales before any path sum. -/
lemma profile_adjacent_linear_markings_bound (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 < C ∧ ∀ g p : ℕ,
      2 ≤ g → 2 ≤ p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ k : ℕ, ∀ d : List ℕ, (k :: d).length = p → ∀ Y ∈ Icc (0 : ℝ) y₀,
        profile P g (k :: d) Y - profile P g ((k + 1) :: d) Y ≤ C *
          ((((k :: d).sum : ℝ) + p + 1) / (complexity g p : ℝ) +
            (((k :: d).sum : ℝ) + 1) * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2) := by
  obtain ⟨Cr, hCr, hcusp⟩ := W_cusp_uniform_bound
  obtain ⟨η, Ds, hη, hηq, hDs, hsep⟩ := separating_linear_markings_bounds P
  obtain ⟨U, hU⟩ := uniform_kernel_moments.2 1
  let B : ℝ := max 1 U
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : ℝ := (16 * Cr + Ds) * B
  refine ⟨η, K, hη, hηq, by dsimp [K]; positivity, ?_⟩
  intro g p hg hp hpη k d hd Y hY
  have hgp : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hhp : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  have hcomp : (complexity g p : ℝ) ≤ 4 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηq hhp.le
    have heq : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    nlinarith only [hpη, he, heq]
  have hdlen : d.length + 1 = p := by simpa only [List.length_cons] using hd
  by_cases had : (k :: d).sum ≤ dimension g (d.length + 1)
  · rw [profile_adjacent_degree_difference P g k d (by omega) Y hY
      (by unfold complexity; omega) had]
    let x : ℝ := (((k :: d).sum : ℝ) + p + 1) / (complexity g p : ℝ)
    let y : ℝ := (((k :: d).sum : ℝ) + 1) * ((p : ℝ) + 2) ^ 2 /
      (complexity g p : ℝ) ^ 2
    let E : ℝ := 16 * Cr * x + Ds * y
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hsum : ∑ l ∈ Finset.range (deficit g (k :: d) + 1),
        (1 + (l : ℝ)) * weight Y l ≤ B := by
      have hm := hU Y hY
      simp only [pow_one] at hm
      exact ((hm.1.sum_le_tsum _ (fun l _ => mul_nonneg (by positivity)
        (weight_nonneg Y hY l))).trans hm.2).trans (le_max_right _ _)
    have hterm (l : ℕ) : (4 : ℝ) ^ g *
        normalizedChildren P g (k + l) (d.map Int.ofNat) Y / W P g p Y ≤ E * (1 + l) := by
      have hm := W_cusp_ratio_ge_genus Cr hcusp P g p hg hp Y hY
      have hh := W_nonsep_cusp_ratio_ge_genus Cr hCr.le hcusp P g p hg hp Y hY
      have hc := normalizedChildren_two_scale_bound P g p k l d hg hp hd Y hY Cr
        (Ds * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2) hCr.le (by positivity)
          hm hh (hsep g p (by omega) (by unfold Stable; omega) hpη Y hY).1
      have hsize : ((k :: d).sum : ℝ) + p + l + 1 ≤
          (((k :: d).sum : ℝ) + p + 1) * (1 + (l : ℝ)) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ ((k :: d).sum : ℝ) + p by positivity)
          (Nat.cast_nonneg (α := ℝ) l)]
      have hksize : ((k + l + 1 : ℕ) : ℝ) / 2 ≤
          (((k :: d).sum : ℝ) + 1) * (1 + (l : ℝ)) := by
        simp only [Nat.cast_add, Nat.cast_one, List.sum_cons]
        nlinarith [Nat.cast_nonneg (α := ℝ) d.sum, Nat.cast_nonneg (α := ℝ) k,
          Nat.cast_nonneg (α := ℝ) l,
          mul_nonneg (show (0 : ℝ) ≤ k + d.sum by positivity) (Nat.cast_nonneg (α := ℝ) l)]
      have hfg : 4 * Cr / (g : ℝ) ≤ 16 * Cr / (complexity g p : ℝ) := by
        apply (div_le_div_iff₀ hgp hhp).mpr
        nlinarith [mul_le_mul_of_nonneg_left hcomp hCr.le]
      have hfirst : 4 * Cr * (((k :: d).sum : ℝ) + p + l + 1) / (g : ℝ) ≤
          (16 * Cr * x) * (1 + (l : ℝ)) := by
        calc
          _ ≤ 4 * Cr * ((((k :: d).sum : ℝ) + p + 1) * (1 + (l : ℝ))) / (g : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity)) hgp.le
          _ = (4 * Cr / (g : ℝ)) * ((((k :: d).sum : ℝ) + p + 1) * (1 + (l : ℝ))) := by ring
          _ ≤ (16 * Cr / (complexity g p : ℝ)) *
              ((((k :: d).sum : ℝ) + p + 1) * (1 + (l : ℝ))) :=
            mul_le_mul_of_nonneg_right hfg (by positivity)
          _ = _ := by dsimp [x]; ring
      have hsecond := mul_le_mul_of_nonneg_right hksize
        (show 0 ≤ Ds * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2 by positivity)
      have hsecond' : ((k + l + 1 : ℕ) : ℝ) / 2 *
          (Ds * ((p : ℝ) + 2) ^ 2 / (complexity g p : ℝ) ^ 2) ≤
            (Ds * y) * (1 + (l : ℝ)) := by
        convert hsecond using 1
        dsimp [y]
        ring
      dsimp [E]
      nlinarith only [hc, hfirst, hsecond']
    rw [hdlen]
    calc
      _ ≤ ∑ l ∈ Finset.range (deficit g (k :: d) + 1), weight Y l * (E * (1 + l)) :=
        Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hterm l) (weight_nonneg Y hY l))
      _ = E * ∑ l ∈ Finset.range (deficit g (k :: d) + 1), (1 + (l : ℝ)) * weight Y l := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ ≤ E * B := mul_le_mul_of_nonneg_left hsum hE
      _ ≤ K * (x + y) := by
        have he : E ≤ (16 * Cr + Ds) * (x + y) := by
          dsimp [E]
          nlinarith [mul_nonneg hCr.le hy, mul_nonneg hDs.le hx]
        simpa only [K, mul_assoc, mul_comm B] using mul_le_mul_of_nonneg_right he hB.le
  · have hz₀ : normalized P g (k :: d) Y = 0 := normalized_excess P g _ Y
      (by simpa only [List.length_cons] using Nat.lt_of_not_ge had)
    have hz₁ : normalized P g ((k + 1) :: d) Y = 0 := normalized_excess P g _ Y
      (by simp only [List.length_cons, List.sum_cons] at *; omega)
    simp only [profile, hz₀, hz₁, zero_div, sub_self]
    positivity
end WP

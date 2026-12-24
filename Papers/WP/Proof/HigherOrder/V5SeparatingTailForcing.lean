import Papers.WP.Proof.Marked.LinearMarkingTailTheorem
import Papers.WP.Proof.HigherOrder.SeparatingCentralRemainder
import Papers.WP.Proof.HigherOrder.FixedPathRemainder

/-! C2 omitted-topology forcing for the ACTUAL separating recursion.
The new linear D.8 window is used directly, with Z=p+ML/a. No coefficient
bound, unknown remainder, square-weight restriction or wanted field is used. -/
noncomputable section
namespace WP.HigherOrder.V5
open Set

/-- The original weighted central source, including its full infinite
kernel sum, has the single-power forcing budget in a small linear window. -/
theorem separating_central_linear_forcing (P : PsiTheory) (A₀ : ℝ) :
    ∃ C B δ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ M : ℝ, 2 ≤ M → 2 * A₀ ≤ M → ∀ a ∈ Ioc (0 : ℝ) A₀,
      ∀ g t L : ℕ, ∀ d : List ℕ, Stable g (d.length + 1) → 2 ≤ L →
      let h : ℝ := complexity g (d.length + 1)
      let Z : ℝ := (d.length + 1 : ℕ) + M * L / a
      Z / h < δ₀ → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |recursiveSeparatingWeightedCentral P g t L d Y| ≤
          C * B ^ L * Z ^ L / h ^ L * ((t : ℝ) + 1) := by
  obtain ⟨C₁, hC₁, hprefix⟩ := recursiveSeparatingWeightedCentral_prefix_limit
  obtain ⟨η, c, Ct, B, hη, _hη1, hc, _hc1, hCt, hB, _henv, hS, _hT, _hfirst⟩ :=
    linear_marking_and_order_ranges P
  let δ₀ := min (1 / 2) (min η c)
  have hδ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ1 : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδη : δ₀ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ₀ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C₁ * Ct, B, δ₀, by positivity, hB, hδ, hδ1, ?_⟩
  intro M hM hMA a ha g t L d hs hL
  dsimp only
  let p := d.length + 1
  let h : ℝ := complexity g p
  let Z : ℝ := (p : ℝ) + M * L / a
  intro hsmall Y hY
  have hh : 0 < h := by
    dsimp [h, p]
    exact_mod_cast (show 0 < complexity g (d.length + 1) by
      unfold Stable complexity at *; omega)
  have hZ : (p : ℝ) + 2 * L ≤ Z := by
    have he := mul_le_mul_of_nonneg_right (show 2 * a ≤ M by linarith [ha.2])
      (Nat.cast_nonneg (α := ℝ) L)
    have he' : 2 * (L : ℝ) ≤ M * L / a :=
      (le_div_iff₀ ha.1).mpr (by nlinarith only [he])
    dsimp [Z]
    linarith
  have hZh : Z < δ₀ * h := (div_lt_iff₀ hh).mp hsmall
  have hpη : (p : ℝ) ≤ η * h := by
    have he := mul_le_mul_of_nonneg_right hδη hh.le
    nlinarith only [hZ, hZh, he, Nat.cast_nonneg (α := ℝ) L]
  have hLc : (L : ℝ) ≤ c * h := by
    have he := mul_le_mul_of_nonneg_right hδc hh.le
    nlinarith only [hZ, hZh, he, Nat.cast_nonneg (α := ℝ) p,
      Nat.cast_nonneg (α := ℝ) L]
  have hg2 : 2 ≤ g := by
    by_contra hg
    have he : h ≤ (p : ℝ) := by
      dsimp [h]
      exact_mod_cast (show complexity g p ≤ p by unfold complexity; omega)
    have he' := mul_le_mul_of_nonneg_right hδ1 hh.le
    nlinarith only [he, he', hZ, hZh, Nat.cast_nonneg (α := ℝ) L]
  have htail := hS g p (by dsimp [p]; omega) hs hpη L hL hLc Y hY
  change markedSplitLossTail P g p 1 L Y ≤ Ct * (B * ((p : ℝ) + L) / h) ^ L at htail
  have hpre := hprefix P g t L d hg2 Y hY
  have hbase : B * ((p : ℝ) + L) / h ≤ B * Z / h := by
    apply div_le_div_of_nonneg_right _ hh.le
    exact mul_le_mul_of_nonneg_left (by linarith only [hZ, Nat.cast_nonneg (α := ℝ) L]) hB.le
  have hpow := pow_le_pow_left₀
    (show 0 ≤ B * ((p : ℝ) + L) / h by positivity) hbase L
  calc
    _ ≤ C₁ * ((t : ℝ) + 1) * markedSplitLossTail P g p 1 L Y := hpre
    _ ≤ C₁ * ((t : ℝ) + 1) * (Ct * (B * ((p : ℝ) + L) / h) ^ L) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ C₁ * ((t : ℝ) + 1) * (Ct * (B * Z / h) ^ L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hCt.le) (by positivity)
    _ = _ := by rw [div_pow, mul_pow]; ring

lemma quadratic_degree_exp_budget (σ : ℝ) (hσ : 0 < σ) (D : ℕ) :
    ((D : ℝ) + 1) ^ 2 ≤ (1 + 2 / σ) ^ 2 * Real.exp (σ * D) := by
  let K : ℝ := 1 + 2 / σ
  have hK : 0 < K := by dsimp [K]; positivity
  have heq : K * (1 + σ / 2 * (D : ℝ)) =
      (D : ℝ) + 1 + σ / 2 * D + 2 / σ := by
    dsimp [K]
    field_simp
    ring
  have he : (D : ℝ) + 1 ≤ K * Real.exp (σ / 2 * D) := by
    have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (σ / 2 * D)) hK.le
    rw [add_comm (σ / 2 * D) 1, heq] at hb
    have hz : 0 ≤ σ / 2 * D + 2 / σ := by positivity
    linarith
  calc
    _ ≤ (K * Real.exp (σ / 2 * D)) ^ 2 := pow_le_pow_left₀ (by positivity) he 2
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 1
      ring

/-- The FULL original fixed-coordinate path of central source errors has
no extra degree or order-scale power in the exponential norm. -/
theorem separating_central_path_linear_forcing (P : PsiTheory) (A₀ σ : ℝ) (hσ : 0 < σ) :
    ∃ C B δ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ M : ℝ, 2 ≤ M → 2 * A₀ ≤ M → ∀ a ∈ Ioc (0 : ℝ) A₀,
      ∀ g L : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length → 2 ≤ L →
      let h : ℝ := complexity g d.length
      let Z : ℝ := (d.length : ℝ) + M * L / a
      Z / h < δ₀ → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |∑ i ∈ Finset.range d.length, ∑ u ∈ Finset.range d[i]!,
          recursiveSeparatingWeightedCentral P g ((beforeCoordinate d i u)[i]!) L
            ((beforeCoordinate d i u).eraseIdx i) Y| ≤
          C * B ^ L * Z ^ L / h ^ L * Real.exp (σ * d.sum) := by
  obtain ⟨K, B, δ₀, hK, hB, hδ, hδ1, hpoint⟩ := separating_central_linear_forcing P A₀
  refine ⟨K * (1 + 2 / σ) ^ 2, B, δ₀, by positivity, hB, hδ, hδ1, ?_⟩
  intro M hM hMA a ha g L d hd hs hL
  dsimp only
  let h : ℝ := complexity g d.length
  let Z : ℝ := (d.length : ℝ) + M * L / a
  intro hsmall Y hY
  let F : ℝ := K * B ^ L * Z ^ L / h ^ L
  have ha0 : 0 < a := ha.1
  have hM0 : 0 ≤ M := by linarith
  have hF : 0 ≤ F := by dsimp [F, Z, h]; positivity
  have hterm (i : ℕ) (hi : i ∈ Finset.range d.length)
      (u : ℕ) (hu : u ∈ Finset.range d[i]!) :
      |recursiveSeparatingWeightedCentral P g ((beforeCoordinate d i u)[i]!) L
          ((beforeCoordinate d i u).eraseIdx i) Y| ≤ F * ((d.sum : ℝ) + 1) := by
    let v := beforeCoordinate d i u
    have hi' : i < d.length := Finset.mem_range.mp hi
    have hiv : i < v.length := by simpa only [v, beforeCoordinate_length] using hi'
    have hlen : (v.eraseIdx i).length + 1 = d.length :=
      (sum_eraseIdx_component v i hiv).2.trans (beforeCoordinate_length d i u)
    have hhead : v[i]! = u := beforeCoordinate_self d i u hi'
    have hparent : Stable g ((v.eraseIdx i).length + 1) := by rwa [hlen]
    have hsmall' : (((v.eraseIdx i).length + 1 : ℕ) + M * L / a) /
        (complexity g ((v.eraseIdx i).length + 1) : ℝ) < δ₀ := by
      simpa only [hlen] using hsmall
    have hb := hpoint M hM hMA a ha g (v[i]!) L (v.eraseIdx i)
      hparent hL hsmall' Y hY
    rw [hlen, hhead] at hb
    have hcomp := (sum_eraseIdx_component d i hi').1
    have huD : u ≤ d.sum := by have hu' := Finset.mem_range.mp hu; omega
    have hle : (u : ℝ) + 1 ≤ (d.sum : ℝ) + 1 := by
      exact_mod_cast (show u + 1 ≤ d.sum + 1 by omega)
    simpa only [v, beforeCoordinate_self d i u hi'] using
      hb.trans (mul_le_mul_of_nonneg_left hle hF)
  have hlookup : (∑ i ∈ Finset.range d.length, (d[i]! : ℝ)) = d.sum := by
    rw [sum_range_getElem]
    exact (map_list_sum (Nat.castAddMonoidHom ℝ) d).symm
  calc
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ u ∈ Finset.range d[i]!,
        |recursiveSeparatingWeightedCentral P g ((beforeCoordinate d i u)[i]!) L
          ((beforeCoordinate d i u).eraseIdx i) Y| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ =>
        Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ u ∈ Finset.range d[i]!, F * ((d.sum : ℝ) + 1) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun u hu => hterm i hi u hu))
    _ = (d.sum : ℝ) * (F * ((d.sum : ℝ) + 1)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_mul, hlookup]
    _ ≤ F * ((d.sum : ℝ) + 1) ^ 2 := by
      nlinarith [mul_nonneg hF (show 0 ≤ (d.sum : ℝ) + 1 by positivity)]
    _ ≤ F * ((1 + 2 / σ) ^ 2 * Real.exp (σ * d.sum)) :=
      mul_le_mul_of_nonneg_left (quadratic_degree_exp_budget σ hσ d.sum) hF
    _ = _ := by dsimp [F]; ring
end WP.HigherOrder.V5

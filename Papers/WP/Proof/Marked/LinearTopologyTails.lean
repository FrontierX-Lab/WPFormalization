import Papers.WP.Proof.Marked.LinearMacroscopicTail
import Papers.WP.Proof.Marked.LinearLossScale
import Papers.WP.Proof.Marked.UniformTopologyTails

/-! v5 Lemma linear-tails: the ORIGINAL smaller-loss S/T tails, in linear
marking and order windows. Both stability minima and the one-marking
comparison are retained. Constants precede all genera, markings and orders. -/
noncomputable section
namespace WP
open Set

lemma uniform_topology_tail_two_markings_linear (P : PsiTheory)
    (kind : ℕ) (hkind : kind = 1 ∨ kind = 2) :
    ∃ η ρ C B : ℝ, 0 < η ∧ η < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 < B ∧
      ∃ H : ℕ, ∀ g p : ℕ, 2 ≤ p → H ≤ complexity g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) →
        ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ ρ * (complexity g p : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀,
          markedSplitLossTail P g p kind L Y ≤
            C * (B * ((p : ℝ) + L) / (complexity g p : ℝ)) ^ L := by
  obtain ⟨D, hD, hsmall⟩ := markedSplitSmallLossTail_cut_bound P
  obtain ⟨ηs, hηs, hηs1, N, Gs, hN, hcut⟩ := small_loss_linear_marking_cutoff D hD
  obtain ⟨ηm, Cm, α, hηm, hηm1, hCm, hα, Gm, hmacro⟩ :=
    markedSplitMacroscopic_exponential_linear P kind N hkind hN
  obtain ⟨ρ, hρ, hρ1, hexp⟩ :=
    Analysis.macroscopic_exponential_le_linear_loss_scale α hα
  let η := min (1 / 4) (min ηs ηm)
  let B : ℝ := max 1 (4 * D)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηq : η ≤ 1 / 4 := min_le_left _ _
  have hηs' : η ≤ ηs := (min_le_right _ _).trans (min_le_left _ _)
  have hηm' : η ≤ ηm := (min_le_right _ _).trans (min_le_right _ _)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨η, ρ, 4 + 2 * Cm, B, hη, by linarith, hρ, hρ1,
    by positivity, hB, 4 * (Gs + Gm + 2), ?_⟩
  intro g p hp hlarge hpη L hL hLρ Y hY
  have hh1 : 1 ≤ complexity g p := by omega
  have hh0 : 0 < (complexity g p : ℝ) := by exact_mod_cast (show 0 < complexity g p by omega)
  have hs : Stable g p := by unfold Stable complexity at *; omega
  have hcomp : (complexity g p : ℝ) ≤ 4 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηq (Nat.cast_nonneg (complexity g p))
    have heq : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by unfold Stable at hs; omega)]
      push_cast
      ring
    nlinarith only [hpη, he, heq]
  have hgAll : Gs + Gm + 2 ≤ g := by
    have he : 4 * ((Gs + Gm + 2 : ℕ) : ℝ) ≤ complexity g p := by exact_mod_cast hlarge
    exact_mod_cast (show ((Gs + Gm + 2 : ℕ) : ℝ) ≤ g by linarith only [he, hcomp])
  have hg2 : 2 ≤ g := by omega
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hps : (p : ℝ) ≤ ηs * (complexity g p : ℝ) :=
    hpη.trans (mul_le_mul_of_nonneg_right hηs' hh0.le)
  have hpm : (p : ℝ) ≤ ηm * (complexity g p : ℝ) :=
    hpη.trans (mul_le_mul_of_nonneg_right hηm' hh0.le)
  have hsbound := hsmall g p kind N L hg2 hp hkind hN hL
    (hcut g (by omega) p hp hps kind) Y hY
  have hmbound := hmacro g (by omega) p hp hpm Y hY
  have hexpbound := hexp (complexity g p) hh0 p (Nat.cast_nonneg p) L hL hLρ
  have hbase : D * ((p : ℝ) + L) / (g : ℝ) ≤
      B * ((p : ℝ) + L) / (complexity g p : ℝ) := by
    apply (div_le_div_iff₀ hgR hh0).mpr
    have he := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ D * ((p : ℝ) + L) by positivity)
    have hf := mul_le_mul_of_nonneg_right (le_max_right 1 (4 * D))
      (show 0 ≤ ((p : ℝ) + L) * (g : ℝ) by positivity)
    nlinarith only [he, hf]
  have hbase' : ((p : ℝ) + L) / (complexity g p : ℝ) ≤
      B * ((p : ℝ) + L) / (complexity g p : ℝ) := by
    apply div_le_div_of_nonneg_right _ hh0.le
    have he := mul_le_mul_of_nonneg_right (le_max_left 1 (4 * D))
      (show (0 : ℝ) ≤ (p : ℝ) + L by positivity)
    simpa only [one_mul] using he
  have ha := pow_le_pow_left₀ (show 0 ≤ D * ((p : ℝ) + L) / (g : ℝ) by positivity) hbase L
  have hb := pow_le_pow_left₀ (show 0 ≤ ((p : ℝ) + L) / (complexity g p : ℝ) by positivity) hbase'
      L
  have he := markedSplitLossTail_small_macro P g p kind N L hg2 hp hkind hN Y hY
  have hm := mul_le_mul_of_nonneg_left (hexpbound.trans hb) hCm.le
  nlinarith only [he, hsbound, hmbound, ha, hm]

lemma uniform_topology_tail_one_marking_linear (P : PsiTheory) :
    ∃ η ρ C B : ℝ, 0 < η ∧ η < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 < B ∧
      ∃ H : ℕ, ∀ g : ℕ, H ≤ complexity g 1 →
        (1 : ℝ) ≤ η * (complexity g 1 : ℝ) →
        ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ ρ * (complexity g 1 : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀,
          markedSplitLossTail P g 1 1 L Y ≤
            C * (B * (1 + (L : ℝ)) / (complexity g 1 : ℝ)) ^ L := by
  obtain ⟨K, hK, G, htransfer⟩ := markedSplitLossTail_one_transfer P
  obtain ⟨η, ρ, C, B, hη, hη1, hρ, hρ1, hC, hB, H, htail⟩ :=
    uniform_topology_tail_two_markings_linear P 2 (Or.inr rfl)
  refine ⟨η / 2, ρ, K * C, 2 * B, by positivity, by linarith,
    hρ, hρ1, by positivity, by positivity, max H (2 * (G + 2) + 1), ?_⟩
  intro g hg hpη L hL hLρ Y hY
  have hgG : G ≤ g := by
    have he := (le_max_right H (2 * (G + 2) + 1)).trans hg
    unfold complexity at he
    omega
  have hg2 : 2 ≤ g := by
    have he := (le_max_right H (2 * (G + 2) + 1)).trans hg
    unfold complexity at he
    omega
  have hcomp : complexity g 1 ≤ complexity g 2 := by unfold complexity; omega
  have hh1 : 0 < (complexity g 1 : ℝ) := by
    exact_mod_cast (show 0 < complexity g 1 by unfold complexity; omega)
  have hpc : (2 : ℝ) ≤ η * (complexity g 2 : ℝ) := by
    have he := mul_le_mul_of_nonneg_left
      (show (complexity g 1 : ℝ) ≤ complexity g 2 by exact_mod_cast hcomp) hη.le
    linarith
  have hLc : (L : ℝ) ≤ ρ * (complexity g 2 : ℝ) := hLρ.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcomp) hρ.le)
  have ht := htail g 2 (by omega)
    (((le_max_left H (2 * (G + 2) + 1)).trans hg).trans hcomp) hpc L hL hLc Y hY
  have hbase : B * ((2 : ℝ) + L) / (complexity g 2 : ℝ) ≤
      (2 * B) * (1 + (L : ℝ)) / (complexity g 1 : ℝ) := by
    calc
      _ ≤ B * ((2 : ℝ) + L) / (complexity g 1 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hh1 (by exact_mod_cast hcomp)
      _ ≤ _ := div_le_div_of_nonneg_right
        (by nlinarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]) hh1.le
  have he := pow_le_pow_left₀
    (show 0 ≤ B * ((2 : ℝ) + L) / (complexity g 2 : ℝ) by positivity) hbase L
  calc
    _ ≤ K * markedSplitLossTail P g 2 2 L Y := htransfer g hgG L Y hY
    _ ≤ K * (C * (B * ((2 : ℝ) + L) / (complexity g 2 : ℝ)) ^ L) :=
      mul_le_mul_of_nonneg_left ht hK.le
    _ ≤ K * (C * ((2 * B) * (1 + (L : ℝ)) / (complexity g 1 : ℝ)) ^ L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC.le) hK.le
    _ = _ := by ring

/-- The enlarged FE13. There is NO square-root restriction and NO omitted
bounded-complexity case: shrinking eta forces every admissible parent
past the uniform thresholds. S starts at loss TWO and T at loss ONE. -/
theorem topology_tails_linear (P : PsiTheory) :
    ∃ η ρ C B : ℝ, 0 < η ∧ η < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 < B ∧
      (∀ g p : ℕ, 1 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) →
        ∀ L : ℕ, 2 ≤ L → (L : ℝ) ≤ ρ * (complexity g p : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀,
          markedSplitLossTail P g p 1 L Y ≤
            C * (B * ((p : ℝ) + L) / (complexity g p : ℝ)) ^ L) ∧
      (∀ g p : ℕ, 2 ≤ p → Stable g p →
        (p : ℝ) ≤ η * (complexity g p : ℝ) →
        ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ ρ * (complexity g p : ℝ) →
        ∀ Y ∈ Icc (0 : ℝ) y₀,
          markedSplitLossTail P g p 2 L Y ≤
            C * (B * ((p : ℝ) + L) / (complexity g p : ℝ)) ^ L) := by
  obtain ⟨ηs, ρs, Cs, Bs, hηs, hηs1, hρs, hρs1, hCs, hBs, Hs, hS⟩ :=
    uniform_topology_tail_two_markings_linear P 1 (Or.inl rfl)
  obtain ⟨ηt, ρt, Ct, Bt, hηt, hηt1, hρt, hρt1, hCt, hBt, Ht, hT⟩ :=
    uniform_topology_tail_two_markings_linear P 2 (Or.inr rfl)
  obtain ⟨ηo, ρo, Co, Bo, hηo, hηo1, hρo, hρo1, hCo, hBo, Ho, hO⟩ :=
    uniform_topology_tail_one_marking_linear P
  let H := Hs + Ht + Ho + 1
  let η := min (min ηs ηt) (min ηo (1 / ((H : ℝ) + 1)))
  let ρ := min ρs (min ρt ρo)
  let C := Cs + Ct + Co
  let B := Bs + Bt + Bo
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs' : η ≤ ηs := (min_le_left _ _).trans (min_le_left _ _)
  have hηt' : η ≤ ηt := (min_le_left _ _).trans (min_le_right _ _)
  have hηo' : η ≤ ηo := (min_le_right _ _).trans (min_le_left _ _)
  have hηH : η * ((H : ℝ) + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < (H : ℝ) + 1)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρs' : ρ ≤ ρs := min_le_left _ _
  have hρt' : ρ ≤ ρt := (min_le_right _ _).trans (min_le_left _ _)
  have hρo' : ρ ≤ ρo := (min_le_right _ _).trans (min_le_right _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hlarge (g p : ℕ) (hp : 1 ≤ p)
      (hpη : (p : ℝ) ≤ η * (complexity g p : ℝ)) : H ≤ complexity g p := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have he := mul_le_mul_of_nonneg_right (hpR.trans hpη)
      (show 0 ≤ (H : ℝ) + 1 by positivity)
    have he' := mul_le_mul_of_nonneg_right hηH (Nat.cast_nonneg (complexity g p))
    exact_mod_cast (show (H : ℝ) ≤ complexity g p by nlinarith only [he, he'])
  refine ⟨η, ρ, C, B, hη, hηs'.trans_lt hηs1, hρ, hρs'.trans_lt hρs1,
    hC, hB, ?_, ?_⟩
  · intro g p hp _hs hpη L hL hLρ Y hY
    have hH := hlarge g p hp hpη
    have hηp := hpη.trans (mul_le_mul_of_nonneg_right hηs' (Nat.cast_nonneg _))
    have hρL := hLρ.trans (mul_le_mul_of_nonneg_right hρs' (Nat.cast_nonneg _))
    by_cases hp1 : p = 1
    · subst p
      norm_num only [Nat.cast_one] at hpη
      have he := hO g (by dsimp [H] at hH; omega)
        (hpη.trans (mul_le_mul_of_nonneg_right hηo' (Nat.cast_nonneg _))) L (by omega)
        (hLρ.trans (mul_le_mul_of_nonneg_right hρo' (Nat.cast_nonneg _))) Y hY
      apply he.trans
      norm_num only [Nat.cast_one]
      apply Analysis.loss_scale_bound_mono Co C Bo B _ _ L hCo.le _ hBo.le _
        (by positivity) (by positivity)
      · dsimp [C]; linarith
      · dsimp [B]; linarith
    · have he := hS g p (by omega) (by dsimp [H] at hH; omega) hηp L
        (by omega) hρL Y hY
      apply he.trans
      apply Analysis.loss_scale_bound_mono Cs C Bs B _ _ L hCs.le _ hBs.le _
        (by positivity) (by positivity)
      · dsimp [C]; linarith
      · dsimp [B]; linarith
  · intro g p hp _hs hpη L hL hLρ Y hY
    have hH := hlarge g p (by omega) hpη
    have he := hT g p hp (by dsimp [H] at hH; omega)
      (hpη.trans (mul_le_mul_of_nonneg_right hηt' (Nat.cast_nonneg _))) L hL
      (hLρ.trans (mul_le_mul_of_nonneg_right hρt' (Nat.cast_nonneg _))) Y hY
    apply he.trans
    apply Analysis.loss_scale_bound_mono Ct C Bt B _ _ L hCt.le _ hBt.le _
      (by positivity) (by positivity)
    · dsimp [C]; linarith
    · dsimp [B]; linarith
end WP

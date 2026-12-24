import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndWindowOperators

/-! The common physical band envelopes hold on the exact near-zero
window, every positive compact window, and the unchanged ordinary cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.UniformCusps

private theorem ordinary_reciprocal_observer_lt_one (m : ℝ) (hm : m ≤ 1 / 16) :
    (uniformHeight m)⁻¹ < 1 := by
  simp only [uniformHeight,one_div,inv_inv]
  have h₁ := Real.sinh_le_sinh.mpr hm
  simp only [Real.sinh_eq] at h₁ ⊢
  have h₂ := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : 0 ≤ (1 / 16 : ℝ)) (by norm_num)
  have h₃ := Real.add_one_le_exp (-(1 / 16) : ℝ)
  norm_num at h₂ h₃
  linarith only [h₁,h₂,h₃]

private theorem actual_ordinary_end_window_envelope_and_gap (S : Set ℝ≥0) (i : Fin 2)
    (A B e m A₁ B₁ A₂ B₂ : ℝ) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16) :
    let L := actualOriginalEndCutoffLevels i.castSucc A B e m A₁ B₁ A₂ B₂
    (∀ s : S, actualOriginalEndLength s.val i.castSucc = 0 →
      L.observerOuter < L.kappaInner / 2 ∧ L.observerOuter < 1) ∧
      ActualOriginalEndWindowEnvelope S i.castSucc L := by
  let a := (uniformHeight (5 / 32))⁻¹
  let b := (uniformHeight (7 / 32))⁻¹
  let c := (uniformHeight m)⁻¹
  have hGap : c < a/2 := by
    have h := actual_ordinary_outer_reciprocal_gap m hm
    dsimp only [a,c]
    linarith
  have h₁ : c < 1 := ordinary_reciprocal_observer_lt_one m hm
  have hc : 0 ≤ c := (inv_pos.mpr (uniform_height_pos m (he.trans hem))).le
  have hA : 0 < a := inv_pos.mpr (uniform_height_pos _ (by norm_num))
  have hW := actual_opening_physical_factor_local_envelope (fun _ : S => (0 : ℝ))
    (fun _ => by norm_num) a b c hA hGap.le h₁.le (fun _ => by
      constructor
      · simpa using hA.le
      · simpa using pow_le_pow_left₀ hc h₁.le (2 : ℕ))
  refine ⟨?_,?_⟩
  · intro s _
    simpa only [actualOriginalEndCutoffLevels,Fin.lastCases_castSucc] using And.intro hGap h₁
  · simpa only [ActualOriginalEndWindowEnvelope,actualOriginalEndLength,actualOriginalEndCutoffLevels,
      Fin.lastCases_castSucc,ModelZeta.rightHalfPlane,a,b,c] using hW

/-- The true three end models on the literal compact opening window use
uniformly square-integrable rows up to and including the zero waist. -/
theorem actual_short_original_end_window_envelopes (S : Set ℝ≥0)
    (hShort : ∀ s : S, s.val ≤ (1 / 64 : ℝ≥0)) (j : Fin 3) :
    let L := actualOriginalEndCutoffLevels j (1 / 32) (1 / 64) (1 / 128) (1 / 64)
      (3 / 32) (5 / 64) (5 / 32) (1 / 8)
    (∀ s : S, actualOriginalEndLength s.val j = 0 →
      L.observerOuter < L.kappaInner / 2 ∧ L.observerOuter < 1) ∧
      ActualOriginalEndWindowEnvelope S j L := by
  induction j using Fin.lastCases with
  | cast i =>
    exact actual_ordinary_end_window_envelope_and_gap S i _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num)
  | last =>
    let ℓ (s : S) : ℝ := s.val
    have hEll (s : S) : ℓ s ≤ 1 / 64 := by exact_mod_cast hShort s
    have hW := actual_opening_physical_factor_local_envelope ℓ
      (fun s => ⟨s.val.property,(hEll s).trans (by norm_num)⟩) (5 / 64) (5 / 32) (1 / 32)
      (by norm_num) (by norm_num) (by norm_num) (fun s => by
        have hSq : (ℓ s) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 :=
          pow_le_pow_left₀ s.val.property (hEll s) (2 : ℕ)
        constructor <;> nlinarith only [hSq,hEll s])
    refine ⟨?_,?_⟩
    · intro s _
      change (1 / 32 : ℝ) < (5 / 64) / 2 ∧ (1 / 32 : ℝ) < 1
      norm_num
    · simpa only [ActualOriginalEndWindowEnvelope,actualOriginalEndLength,actualOriginalEndCutoffLevels,
        Fin.lastCases_last,ModelZeta.rightHalfPlane,ℓ] using hW

/-- Away from zero the chosen original marked waists have common
positive lower and upper bounds and the ordinary cusps retain theirs. -/
theorem actual_positive_original_end_window_envelopes (S : Set ℝ≥0) (hS : IsCompact S)
    (hNE : S.Nonempty) (hPos : ∀ s : S, 0 < s.val.val) (j : Fin 3)
    (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16)
    (hAB₁ : A < B₁) (hB₁A₁ : B₁ < A₁) (hA₁B₂ : A₁ < B₂) (hB₂A₂ : B₂ < A₂) :
    let L := actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂
    (∀ s : S, actualOriginalEndLength s.val j = 0 →
      L.observerOuter < L.kappaInner / 2 ∧ L.observerOuter < 1) ∧
      ActualOriginalEndWindowEnvelope S j L := by
  induction j using Fin.lastCases with
  | cast i => exact actual_ordinary_end_window_envelope_and_gap S i A B e m A₁ B₁ A₂ B₂ he hem hm
  | last =>
    let ℓ (s : S) : ℝ := s.val
    obtain ⟨a,ha,haMin⟩ := hS.exists_isLeast hNE
    obtain ⟨b,hb,hbMax⟩ := hS.exists_isGreatest hNE
    have hEll (s : S) : (a : ℝ) ≤ ℓ s ∧ ℓ s ≤ (b : ℝ) := ⟨haMin s.property,hbMax s.property⟩
    have ha' : 0 < (a : ℝ) := hPos ⟨a,ha⟩
    have hW := actual_positive_physical_factor_local_envelope ℓ (a : ℝ) (b : ℝ) B₁ A₂ A
      ha' (hEll ⟨a,ha⟩).2 hEll (hB.trans (hBA.trans hAB₁))
      (hB₁A₁.trans (hA₁B₂.trans hB₂A₂)).le (hB.trans hBA).le hAB₁
    refine ⟨?_,?_⟩
    · intro s h
      rw [actualOriginalEndLength,Fin.lastCases_last] at h
      have h' : s.val.val = 0 := h
      exact ((hPos s).ne' h').elim
    · simpa only [ActualOriginalEndWindowEnvelope,actualOriginalEndLength,actualOriginalEndCutoffLevels,
        Fin.lastCases_last,ModelZeta.rightHalfPlane,ℓ] using hW

end WP.V5.Spectral.SchulzeExact

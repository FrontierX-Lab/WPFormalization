import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseQuarterRank

/-! Extend a subsequence by admissible cusp counts with the identical
finite cubic parameter. The marked chart proofs can then be used on
full genus sequences without changing the sampled subsequence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology Classical
universe u v w

namespace WP.V5.DenseGeometry

private def collapseReferenceCusps (c : ℝ) (g : ℕ) : ℕ :=
  ⌊(g:ℝ)^3*(c+(Real.log (g:ℝ)^2)⁻¹)⌋₊

private theorem collapse_reference_window {c : ℝ} (hc : 0 ≤ c) :
    CollapseWindow (collapseReferenceCusps c) ∧
      Tendsto (fun g => (collapseReferenceCusps c g:ℝ)/(g:ℝ)^3) atTop (𝓝 c) := by
  let l (g : ℕ) : ℝ := Real.log (g:ℝ)
  let ϕ (g : ℕ) : ℝ := c+(l g ^ 2)⁻¹
  let r (g : ℕ) : ℝ := (collapseReferenceCusps c g:ℝ)/(g:ℝ)^3
  have hNat : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp hNat
  have hLogSq : Tendsto (fun g => (l g)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hLog
  have hϕ : Tendsto ϕ atTop (𝓝 c) := by simpa only [ϕ,add_zero,Function.comp_def] using
    (tendsto_inv_atTop_zero.comp hLogSq).const_add c
  have hInv : Tendsto (fun g : ℕ => ((g:ℝ)^3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp hNat)
  have hF (g : ℕ) (hg : 0 < g) :
      ϕ g-((g:ℝ)^3)⁻¹ ≤ r g ∧ r g ≤ ϕ g := by
    have hg₀ : 0 < (g:ℝ) := by exact_mod_cast hg
    have hg₃ := pow_pos hg₀ 3
    have hNonneg : 0 ≤ ϕ g := add_nonneg hc (inv_nonneg.mpr (sq_nonneg _))
    have hLow := Nat.lt_floor_add_one ((g:ℝ)^3 * ϕ g)
    have hHigh := Nat.floor_le (mul_nonneg hg₃.le hNonneg)
    change (g:ℝ)^3 * ϕ g < (collapseReferenceCusps c g:ℝ)+1 at hLow
    change (collapseReferenceCusps c g:ℝ) ≤ (g:ℝ)^3 * ϕ g at hHigh
    refine ⟨?_,(div_le_iff₀ hg₃).mpr (by linarith only [hHigh])⟩
    apply (le_div_iff₀ hg₃).mpr
    have hDen : (ϕ g - ((g:ℝ)^3)⁻¹)*(g:ℝ)^3 = ϕ g*(g:ℝ)^3-1 := by
      field_simp [hg₀.ne']
    rw [hDen]
    linarith
  have hRatio : Tendsto r atTop (𝓝 c) := by
    have hLower : Tendsto (fun g : ℕ => ϕ g - ((g:ℝ)^3)⁻¹) atTop (𝓝 c) := by
      simpa only [sub_zero] using hϕ.sub hInv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hϕ
      ((eventually_gt_atTop 0).mono (fun g hg => (hF g hg).1))
      ((eventually_gt_atTop 0).mono (fun g hg => (hF g hg).2))
  refine ⟨?_,hRatio⟩
  have hSmall : Tendsto (fun g : ℕ => (l g)^4/(g:ℝ)^3) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 3) 4 (by norm_num)).tendsto_div_nhds_zero.comp hNat
    simpa only [Function.comp_def,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,
      show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using h
  have hInf : Tendsto (fun g => l g ^ 2 - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) hLogSq
  apply tendsto_atTop_mono' atTop _ hInf
  filter_upwards [eventually_gt_atTop (1:ℕ),hSmall.eventually_lt_const zero_lt_one]
    with g hg hSmall
  have hg₀ : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hg₁ : (1:ℝ)<g := by exact_mod_cast hg
  have hl : 0 < l g := Real.log_pos hg₁
  have h₅ := (hF g (by omega)).1
  have h₆ : 0 ≤ l g ^ 4 := pow_nonneg hl.le _
  calc
    _ ≤ (ϕ g - ((g:ℝ)^3)⁻¹)*(l g)^4 := by
      have he : (ϕ g - ((g:ℝ)^3)⁻¹)*(l g)^4 =
          c*(l g)^4 + (l g)^2 - (l g)^4/(g:ℝ)^3 := by
        dsimp only [ϕ]
        field_simp [hl.ne',hg₀.ne']
      rw [he]
      linarith only [hSmall,mul_nonneg hc h₆]
    _ ≤ r g * (l g)^4 := mul_le_mul_of_nonneg_right h₅ h₆
    _ = _ := by dsimp only [r,l]; ring

private theorem tendsto_filling_range {E : Type*} {F : Filter E}
    (a : ℕ → ℕ) (f alt : ℕ → E)
    (hf : Tendsto (f ∘ a) atTop F) (hAlt : Tendsto alt atTop F) :
    Tendsto (fun g => if g ∈ range a then f g else alt g) atTop F := by
  apply tendsto_def.mpr
  intro S hS
  obtain ⟨j,hj⟩ := eventually_atTop.mp (hf.eventually hS)
  filter_upwards [hAlt.eventually hS,eventually_ge_atTop ((Finset.range j).sup a+1)]
    with g halt hg
  change (if g ∈ range a then f g else alt g) ∈ S
  by_cases h : g ∈ range a
  · obtain ⟨k,rfl⟩ := h
    have hk : j ≤ k := by
      by_contra! hk
      have hb := Finset.le_sup (f:=a) (Finset.mem_range.mpr hk)
      omega
    rw [ite_eq_left (mem_range_self _)]
    exact hj k hk
  · rwa [ite_eq_right h]

/-- Every actual finite-crossover subsequence admits an original
full genus extension with the same logarithmic collapse window. -/
theorem exists_collapse_cusp_sequence_extension
    (n a : ℕ → ℕ) (hw : CollapseWindow n) (ha : Tendsto a atTop atTop)
    (c : ℝ) (hc : 0 ≤ c)
    (hRatio : Tendsto (fun j => (n (a j):ℝ)/(a j:ℝ)^3) atTop (𝓝 c)) :
    ∃ p : ℕ → ℕ, (∀ j, p (a j) = n (a j)) ∧ CollapseWindow p ∧
      Tendsto (fun g => (p g:ℝ)/(g:ℝ)^3) atTop (𝓝 c) := by
  obtain ⟨hAltW,hAltR⟩ := collapse_reference_window hc
  let p g := if g ∈ range a then n g else collapseReferenceCusps c g
  refine ⟨p,fun j => ite_eq_left (mem_range_self j),?_,?_⟩
  · let f g := (n g:ℝ)*Real.log (g:ℝ)^4/(g:ℝ)^3
    let v g := (collapseReferenceCusps c g:ℝ)*Real.log (g:ℝ)^4/(g:ℝ)^3
    have h := tendsto_filling_range a f v (hw.comp ha) hAltW
    apply h.congr'
    exact Eventually.of_forall fun g => by
      by_cases h : g ∈ range a
      · simp only [p, f, v, ite_eq_left h]
      · simp only [p, f, v, ite_eq_right h]
  · let f g := (n g:ℝ)/(g:ℝ)^3
    let v g := (collapseReferenceCusps c g:ℝ)/(g:ℝ)^3
    have h := tendsto_filling_range a f v hRatio hAltR
    apply h.congr'
    exact Eventually.of_forall fun g => by
      by_cases h : g ∈ range a
      · simp only [p, f, v, ite_eq_left h]
      · simp only [p, f, v, ite_eq_right h]

open WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.PruningCapScoreComparison

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (Reg : SpectralClassicalRegularity W hG)

/-- The full-sequence finite-regime proofs imply the original arbitrary
logarithmic-window conclusion, without changing any subsequence sample. -/
theorem original_dense_rank_and_nontight_of_full_branch_laws
    (hClassical : FinitePunctureNegativeFormBound W hG) (n : ℕ → ℕ) (hw : CollapseWindow n)
    (hFinite : ∀ (p : ℕ → ℕ) (c : ℝ), 0 ≤ c → CollapseWindow p →
      Tendsto (fun g => (p g:ℝ)/(g:ℝ)^3) atTop (𝓝 c) →
        ∀ (k : ℕ) (t : ℝ≥0), 0 < t →
          Tendsto (sourceCollapsePrefixShortfall W hG Reg p (k+1) t) atTop (𝓝 0)) :
    (∀ (k : ℕ) (e : ℝ), 0 < e → Tendsto (fun g => wpProbability G g (n g)
      {X | e < |supercriticalScale P g (n g) *
        sourceDensePositiveQuarterRank W hG Reg g (n g) k X|}) atTop (𝓝 0)) ∧
    (∀ K : Set (PointMeasure ℝ≥0), IsCompact K →
      Tendsto (fun g => wpProbability G g (n g)
        {X | sourceDenseSpectrumPointAg W hG Reg g (n g) X ∈ K}) atTop (𝓝 0)) := by
  have hSubseq (k : ℕ) (t : ℝ≥0) (ht : 0 < t) (a : ℕ → ℕ) (ha : Tendsto a atTop atTop)
      (c : ℝ) (hc : 0 ≤ c) (hr : Tendsto (fun j => (n (a j):ℝ)/(a j:ℝ)^3) atTop (𝓝 c)) :
      Tendsto (sourceCollapsePrefixShortfall W hG Reg n (k+1) t ∘ a) atTop (𝓝 0) := by
    obtain ⟨p,hAgree,hwp,hrp⟩ := exists_collapse_cusp_sequence_extension n a hw ha c hc hr
    apply ((hFinite p c hc hwp hrp k t ht).comp ha).congr'
    exact Eventually.of_forall fun j => by
      let f (m : ℕ) := wpProbability G (a j) m
        {X | (sourceDenseSpectrumPointAg W hG Reg (a j) m X).count ℝ≥0
          (nnrealPrefixWindow t) < k+1}
      change f (p (a j)) = f (n (a j))
      rw [hAgree j]
  apply original_dense_rank_and_nontight_of_cutoff_branches W hG Reg hClassical n hw
  · intro k t ht a ha hr
    exact hSubseq k t ht a ha 0 le_rfl hr
  · intro k t ht a ha c hc hr
    exact hSubseq k t ht a ha c hc.le hr

end WP.V5.DenseGeometry

import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PositiveLocalPinchingGreenRows

/-! The actual signed rows have pointwise continuity across the opening
and throughout every positive collar, at a fixed physical sample. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- For separated physical samples, the literal scalar and normal rows
are jointly continuous in the spectral argument and moving waist. -/
theorem continuousAt_actual_pinching_rows {T : Type*} [TopologicalSpace T]
    (p : T) (z : T → ℂ) (ell : T → ℝ) (hz : ContinuousAt z p) (he : ContinuousAt ell p)
    (hz₀ : 1/2 < (z p).re) (hEll : ∀ q, 0 ≤ ell q) (a b θ : ℝ)
    (ha : 0 < a) (hab : b < a) (hZero : ell p = 0 → b ≤ a/2 ∧ b < 1) :
    ContinuousAt (fun q => pinchingSeparatedGreenRow (z q) (ell q) a b θ) p ∧
      ContinuousAt (fun q => pinchingSeparatedNormalRow (z q) (ell q) a b θ) p := by
  let r := ((1/2 : ℝ)+(z p).re)/2
  let R := (z p).re+1
  let M := ‖z p‖+1
  let α := Int.fract θ
  let Q (q : T) : ℂ × ℝ × ℝ × ℝ := (z q,ell q,a,α)
  have hr : 1/2 < r := by dsimp only [r]; linarith
  have hR : (z p).re < R := lt_add_one _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hM' : ‖z p‖ < M := lt_add_one _
  have hRep : α+(Int.floor θ : ℝ)=θ := Int.fract_add_floor θ
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hα' : |α| ≤ 1 := by simpa only [abs_of_nonneg hα.1] using hα.2
  have hQ : ContinuousAt Q p := hz.prodMk (he.prodMk (continuousAt_const.prodMk continuousAt_const))
  have hRe : ContinuousAt (fun q : T => (z q).re) p := Complex.continuous_re.continuousAt.comp hz
  have hSpec : ∀ᶠ q in 𝓝 p, r ≤ (z q).re ∧ (z q).re ≤ R ∧ ‖z q‖ ≤ M := by
    have hr' : r < (z p).re := by dsimp only [r]; linarith
    filter_upwards [continuousAt_const.eventually_lt hRe hr',hRe.eventually_lt continuousAt_const hR,
      hz.norm.eventually_lt continuousAt_const hM'] with q h₁ h₂ h₃
    exact ⟨h₁.le,h₂.le,h₃.le⟩
  let G (v : ℂ × ℝ × ℝ × ℝ) := pinchingSeparatedGreenRow v.1 v.2.1 v.2.2.1 b v.2.2.2
  let N (v : ℂ × ℝ × ℝ × ℝ) := pinchingSeparatedNormalRow v.1 v.2.1 v.2.2.1 b v.2.2.2
  have hBoth : ContinuousAt (fun q => pinchingSeparatedGreenRow (z q) (ell q) a b α) p ∧
      ContinuousAt (fun q => pinchingSeparatedNormalRow (z q) (ell q) a b α) p := by
    by_cases he₀ : ell p = 0
    swap
    · let B := max b 0
      let A := (B+a)/2
      let δ := ell p/2
      let L := ell p+1
      have hp : 0 < ell p := (hEll p).lt_of_ne (Ne.symm he₀)
      have hδ : 0 < δ := half_pos hp
      have hD : δ < ell p := half_lt_self hp
      have hL : ell p < L := lt_add_one _
      have hB : 0 ≤ B := le_max_right _ _
      have hBa : B < a := max_lt hab ha
      have hBA : B < A := by dsimp only [A]; linarith
      have hAa : A < a := by dsimp only [A]; linarith
      let V : Set (ℂ × ℝ × ℝ × ℝ) := {v | r ≤ v.1.re ∧ v.1.re ≤ R ∧ ‖v.1‖ ≤ M ∧
        δ ≤ v.2.1 ∧ v.2.1 ≤ L ∧ A ≤ v.2.2.1 ∧ v.2.2.1 ≤ a ∧ |v.2.2.2| ≤ 1}
      have hV : ∀ᶠ q in 𝓝 p, Q q ∈ V := by
        filter_upwards [hSpec,continuousAt_const.eventually_lt he hD,he.eventually_lt continuousAt_const hL]
          with q h₁ h₂ h₃
        exact ⟨h₁.1,h₁.2.1,h₁.2.2,h₂.le,h₃.le,hAa.le,le_rfl,hα'⟩
      have hpV : p ∈ Q ⁻¹' V := Filter.Eventually.self_of_nhds hV
      have hQ' : Tendsto Q (𝓝 p) (𝓝[V] (Q p)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hQ.tendsto,hV⟩
      have hRows : ContinuousOn G V ∧ ContinuousOn N V :=
        continuousOn_positive_local_pinching_rows δ L A a B r R M b hδ
          (hD.trans hL).le (hB.trans_lt hBA) hAa.le hB hBA hr hM (le_max_left _ _)
      have hg : Tendsto G (𝓝[V] (Q p)) (𝓝 (G (Q p))) := hRows.1 (Q p) hpV
      have hn : Tendsto N (𝓝[V] (Q p)) (𝓝 (N (Q p))) := hRows.2 (Q p) hpV
      change ContinuousAt (G ∘ Q) p ∧ ContinuousAt (N ∘ Q) p
      exact ⟨hg.comp hQ',hn.comp hQ'⟩
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have hDec : ∀ᶠ q in 𝓝 p, ell q ≤ 1 ∧ 2*ell q ≤ a := by
        have hδ : 0 < min 1 (a/2) := lt_min zero_lt_one (half_pos ha)
        have hl : ell p < min 1 (a/2) := by simpa only [he₀] using hδ
        filter_upwards [he.eventually_lt continuousAt_const hl] with q hq
        exact ⟨(hq.trans_le (min_le_left _ _)).le,by linarith only [hq.trans_le (min_le_right _ _)]⟩
      have hDom : ∀ᶠ q in 𝓝 p,
          r ≤ (z q).re ∧ (z q).re ≤ R ∧ ‖z q‖ ≤ M ∧
          0 ≤ ell q ∧ ell q ≤ 1 ∧ 2*ell q ≤ a ∧ a ≤ a ∧ α ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [hSpec,hDec] with q h₁ h₂
        exact ⟨h₁.1,h₁.2.1,h₁.2.2,hEll q,h₂.1,h₂.2,le_rfl,hα⟩
      have h := tendsto_pinching_opposite_rows_zero (𝓝 p) z ell (fun _ => a) (fun _ => α)
        b r R a M hb hr ha hM (by simpa only [he₀] using he.tendsto) hDom
      simpa only [ContinuousAt,he₀,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
        ite_eq_right hb.not_gt,lt_irrefl,and_false,ite_false] using h
    · subst b
      simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,lt_irrefl,false_and,ite_false]
      exact ⟨continuousAt_const,continuousAt_const⟩
    · obtain ⟨hbA,hb₁⟩ := hZero he₀
      let V : Set (ℂ × ℝ × ℝ × ℝ) := {v | r ≤ v.1.re ∧ v.1.re ≤ R ∧ ‖v.1‖ ≤ M ∧
        0 ≤ v.2.1 ∧ v.2.1 ≤ a ∧ a ≤ v.2.2.1 ∧ Real.sqrt (v.2.1^2+b^2) ≤ 1 ∧
        v.2.2.2 ∈ Icc (0 : ℝ) 1}
      have hS : ContinuousAt (fun q : T => Real.sqrt (ell q^2+b^2)) p :=
        Real.continuous_sqrt.continuousAt.comp ((he.pow 2).add continuousAt_const)
      have hS' : Real.sqrt (ell p^2+b^2) < 1 := by
        rw [he₀,show (0 : ℝ)^2 = 0 by norm_num,zero_add,Real.sqrt_sq_eq_abs,abs_of_pos hb]
        exact hb₁
      have hV : ∀ᶠ q in 𝓝 p, Q q ∈ V := by
        have hl : ell p < a := by simpa only [he₀] using ha
        filter_upwards [hSpec,he.eventually_lt continuousAt_const hl,
          hS.eventually_lt continuousAt_const hS'] with q h₁ h₂ h₃
        exact ⟨h₁.1,h₁.2.1,h₁.2.2,hEll q,h₂.le,le_rfl,h₃.le,hα⟩
      have hpV : p ∈ Q ⁻¹' V := Filter.Eventually.self_of_nhds hV
      have hQ' : Tendsto Q (𝓝 p) (𝓝[V] (Q p)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hQ.tendsto,hV⟩
      have hRows : ContinuousOn G V ∧ ContinuousOn N V :=
        let h := continuousOn_pinching_retained_rows r R a M b hr ha hM hb hbA
        ⟨h.1,h.2.1⟩
      have hg : Tendsto G (𝓝[V] (Q p)) (𝓝 (G (Q p))) := hRows.1 (Q p) hpV
      have hn : Tendsto N (𝓝[V] (Q p)) (𝓝 (N (Q p))) := hRows.2 (Q p) hpV
      change ContinuousAt (G ∘ Q) p ∧ ContinuousAt (N ∘ Q) p
      exact ⟨hg.comp hQ',hn.comp hQ'⟩
  have hRepEq (q : T) := pinching_separated_rows_add_integer (z q) (ell q) a b α (Int.floor θ)
  exact ⟨hBoth.1.congr (Eventually.of_forall fun q => by simpa only [hRep] using (hRepEq q).1.symm),
    hBoth.2.congr (Eventually.of_forall fun q => by simpa only [hRep] using (hRepEq q).2.symm)⟩

end WP.V5.Spectral.SchulzeExact

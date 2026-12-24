import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevShearedRatioCoefficient

/-! Passing the original printed second-order precision through the normalized spectral ratio. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Filter PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

private def mat2AdjugateCLM : Mat2 →L[ℂ] Mat2 :=
  { toFun := Matrix.adjugate
    map_add' := by
      intro P Q
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]
    map_smul' := by
      intro c P
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    cont := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      change Continuous (fun F : Mat2 => Matrix.adjugate F i j)
      fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two] <;> fun_prop }

private theorem tendsto_kapaevPrintedJet {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (hz : Tendsto z l (𝓝 0)) (H y : ℂ) :
    Tendsto (fun r => kapaevPrintedJet H y (z r)) l (𝓝 (1 : Mat2)) := by
  have hC : Continuous (kapaevPrintedJet H y) := by
    unfold kapaevPrintedJet
    fun_prop
  have h0 : kapaevPrintedJet H y 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kapaevPrintedJet]
  simpa only [h0, Function.comp_def] using (hC.tendsto 0).comp hz

/-- The coefficient is stable under the original second-order spectral precision. -/
theorem tendsto_kapaevShearedRatioDiagonal_of_precision {ι : Type*} {l : Filter ι}
    {z s : ι → ℂ} {P Q : ι → Mat2} {H J y v : ℂ} (hz : Tendsto z l (𝓝 0))
    (hSz : ∀ᶠ i in l, s i * (z i) ^ 2 = 1)
    (hP : Tendsto (fun i => s i • (P i - kapaevPrintedJet H y (z i))) l (𝓝 0))
    (hQ : Tendsto (fun i => s i • (Q i - kapaevPrintedJet J v (z i))) l (𝓝 0)) :
    Tendsto (fun i => s i * (kapaevShearedRatioDiagonal H J (z i) (P i) (Q i) - 1))
      l (𝓝 (((y - v) - (H - J) ^ 2) / 2)) := by
  let P₀ (i : ι) := kapaevPrintedJet H y (z i)
  let Q₀ (i : ι) := kapaevPrintedJet J v (z i)
  let A := mat2AdjugateCLM
  let B (X Y : Mat2) := infinityUnit * (X * A Y) * infinityUnit
  have hP₀ : Tendsto P₀ l (𝓝 1) := tendsto_kapaevPrintedJet hz H y
  have hQ₀ : Tendsto Q₀ l (𝓝 1) := tendsto_kapaevPrintedJet hz J v
  have hz₂ := hz.pow 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz₂
  have hQlim : Tendsto Q l (𝓝 1) := by
    have hL := hQ₀.add (hz₂.smul hQ)
    simp only [zero_smul, add_zero] at hL
    apply hL.congr'
    filter_upwards [hSz] with i hi
    change Q₀ i + (z i) ^ 2 • (s i • (Q i - Q₀ i)) = Q i
    rw [smul_smul, mul_comm, hi, one_smul]
    abel
  have hAQ : Tendsto (fun i => A (Q i)) l (𝓝 (A 1)) := (A.continuous.tendsto 1).comp hQlim
  have hAQerr : Tendsto (fun i => A (s i • (Q i - Q₀ i))) l (𝓝 0) := by
    simpa only [map_zero, Function.comp_def, Q₀] using (A.continuous.tendsto 0).comp hQ
  have hf := (hP.mul hAQ).add (hP₀.mul hAQerr)
  simp only [zero_mul, mul_zero, zero_add] at hf
  have hD : Tendsto (fun i => s i • (B (P i) (Q i) - B (P₀ i) (Q₀ i))) l (𝓝 0) := by
    have hU : Tendsto (fun _ : ι => infinityUnit) l (𝓝 infinityUnit) := tendsto_const_nhds
    have hL := (hU.mul hf).mul hU
    simp only [mul_zero, zero_mul] at hL
    apply hL.congr'
    apply Eventually.of_forall
    intro i
    change infinityUnit * ((s i • (P i - P₀ i)) * A (Q i) +
        P₀ i * A (s i • (Q i - Q₀ i))) * infinityUnit =
      s i • (B (P i) (Q i) - B (P₀ i) (Q₀ i))
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [B, map_sub]
    noncomm_ring
  have hEntry (i j : Fin 2) : Tendsto
      (fun r => (s r • (B (P r) (Q r) - B (P₀ r) (Q₀ r))) i j) l (𝓝 (0 : ℂ)) := by
    have hE : Continuous (fun M : Mat2 => M i j) := (continuous_apply j).comp (continuous_apply i)
    simpa only [Matrix.zero_apply, Function.comp_def] using (hE.tendsto (0 : Mat2)).comp hD
  have hDiff : Tendsto (fun i => s i * (kapaevShearedRatioDiagonal H J (z i) (P i) (Q i) -
      kapaevShearedRatioDiagonal H J (z i) (P₀ i) (Q₀ i))) l (𝓝 0) := by
    have hH : Tendsto (fun _ : ι => H - J) l (𝓝 (H - J)) := tendsto_const_nhds
    have hL := (hEntry 0 0).add ((hH.mul hz).mul (hEntry 1 0))
    simp only [mul_zero, add_zero] at hL
    apply hL.congr'
    apply Eventually.of_forall
    intro i
    change (s i • (B (P i) (Q i) - B (P₀ i) (Q₀ i))) 0 0 +
        (H - J) * z i * (s i • (B (P i) (Q i) - B (P₀ i) (Q₀ i))) 1 0 = _
    unfold kapaevShearedRatioDiagonal
    have hA (M : Mat2) : A M = M.adjugate := rfl
    simp only [B, hA, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  let c := ((y - v) - (H - J) ^ 2) / 2
  let d := kapaevPrintedRatioFourth H J y v
  have hJet : Tendsto
      (fun i => s i * (kapaevShearedRatioDiagonal H J (z i) (P₀ i) (Q₀ i) - 1)) l (𝓝 c) := by
    have hc : Tendsto (fun _ : ι => c) l (𝓝 c) := tendsto_const_nhds
    have hd : Tendsto (fun _ : ι => d) l (𝓝 d) := tendsto_const_nhds
    have hL := hc.add (hd.mul hz₂)
    simp only [mul_zero, add_zero] at hL
    apply hL.congr'
    filter_upwards [hSz] with i hi
    change c + d * (z i) ^ 2 =
      s i * (kapaevShearedRatioDiagonal H J (z i)
        (kapaevPrintedJet H y (z i)) (kapaevPrintedJet J v (z i)) - 1)
    rw [kapaevShearedRatioDiagonal_printed]
    change c + d * (z i) ^ 2 = s i * (1 + c * (z i) ^ 2 + d * (z i) ^ 4 - 1)
    calc
      _ = (s i * (z i) ^ 2) * (c + d * (z i) ^ 2) := by rw [hi, one_mul]
      _ = _ := by ring
  have Hlim := hDiff.add hJet
  simp only [zero_add] at Hlim
  apply Hlim.congr'
  apply Eventually.of_forall
  intro i
  ring

end WP.Analysis.PainleveKapaevActual

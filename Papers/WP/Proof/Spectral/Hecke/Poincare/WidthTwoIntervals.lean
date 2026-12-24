import Papers.WP.Proof.Spectral.Hecke.Poincare.WordLengthSeries

/-! At width two the original signed Hecke digit transformations partition
the projective interval. Length conservation is the telescoping of their
actual rational endpoints under any original prefix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Set Matrix
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof

structure PositiveConeMap (M : ConeMatrix) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  det_one : M.det = 1
  column_ge_one : ∀ j, 1 ≤ coneColumn M j

theorem coneColumn_mul (M N : ConeMatrix) (j : Fin 2) :
    coneColumn (M*N) j = coneColumn M 0*N 0 j + coneColumn M 1*N 1 j := by
  simp only [coneColumn,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem coneColumn_mul_ge {M N : ConeMatrix} {c : ℝ}
    (hM : ∀ j, c ≤ coneColumn M j) (hN : ∀ i j, 0 ≤ N i j) (j : Fin 2) :
    c * coneColumn N j ≤ coneColumn (M*N) j := by
  rw [coneColumn_mul]
  change c * (N 0 j + N 1 j) ≤ _
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hM 0) (hN 0 j))
    (mul_le_mul_of_nonneg_right (hM 1) (hN 1 j))

theorem PositiveConeMap.one : PositiveConeMap (1 : ConeMatrix) := by
  refine ⟨?_,Matrix.det_one,?_⟩
  · intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  · intro j
    fin_cases j <;> norm_num [coneColumn,Matrix.one_apply]

theorem PositiveConeMap.mul {M N : ConeMatrix} (hM : PositiveConeMap M) (hN : PositiveConeMap N) :
    PositiveConeMap (M*N) := by
  refine ⟨?_,by rw [Matrix.det_mul,hM.det_one,hN.det_one,mul_one],?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hM.nonneg i k) (hN.nonneg k j))
  · intro j
    have h := coneColumn_mul_ge hM.column_ge_one hN.nonneg j
    rw [one_mul] at h
    exact (hN.column_ge_one j).trans h

theorem coneDigit_positive_map {w : ℝ} (hw : 2 ≤ w) (d : HeckeDigit) :
    PositiveConeMap (coneDigit w d) := by
  refine ⟨coneDigit_nonneg hw d,?_,?_⟩
  · rcases d with ⟨b,n⟩
    cases b <;> norm_num [coneDigit,Matrix.det_fin_two] <;> ring
  · intro j
    rcases d with ⟨b,n⟩
    have hProd : 2 ≤ ((n:ℝ)+1)*w := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    cases b <;> fin_cases j <;> norm_num [coneDigit,coneColumn] <;> linarith

theorem coneWord_positive_map {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) :
    PositiveConeMap (coneWord w ds) := by
  induction ds with
  | nil => exact PositiveConeMap.one
  | cons d ds ih => exact (coneDigit_positive_map hw d).mul ih

def coneDenominator (M : ConeMatrix) (t : ℝ) : ℝ :=
  coneColumn M 0 * t + coneColumn M 1 * (1-t)

def coneProjective (M : ConeMatrix) (t : ℝ) : ℝ :=
  (M 0 0 * t + M 0 1 * (1-t))/coneDenominator M t

theorem coneDenominator_ge_one {M : ConeMatrix} (hM : PositiveConeMap M) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : 1 ≤ coneDenominator M t := by
  have h₀ := mul_le_mul_of_nonneg_right (hM.column_ge_one 0) ht.1
  have h₁ := mul_le_mul_of_nonneg_right (hM.column_ge_one 1) (sub_nonneg.mpr ht.2)
  unfold coneDenominator
  linarith

theorem coneDenominator_pos {M : ConeMatrix} (hM : PositiveConeMap M) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : 0 < coneDenominator M t :=
  zero_lt_one.trans_le (coneDenominator_ge_one hM ht)

theorem coneProjective_mem {M : ConeMatrix} (hM : PositiveConeMap M) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : coneProjective M t ∈ Icc (0:ℝ) 1 := by
  have hp := coneDenominator_pos hM ht
  have hb : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg (hM.nonneg 0 0) ht.1) (mul_nonneg (hM.nonneg 0 1) hb)) hp.le
  · apply (div_le_one hp).2
    unfold coneDenominator coneColumn
    nlinarith only [mul_nonneg (hM.nonneg 1 0) ht.1,mul_nonneg (hM.nonneg 1 1) hb]

theorem continuousAt_coneProjective {M : ConeMatrix} (hM : PositiveConeMap M) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : ContinuousAt (coneProjective M) t := by
  unfold coneProjective
  apply ContinuousAt.div
  · fun_prop
  · unfold coneDenominator
    fun_prop
  · exact (coneDenominator_pos hM ht).ne'

theorem coneProjective_mul {M N : ConeMatrix} (hM : PositiveConeMap M) (hN : PositiveConeMap N)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    coneProjective (M*N) t = coneProjective M (coneProjective N t) := by
  let a := N 0 0 * t + N 0 1 * (1-t)
  let b := N 1 0 * t + N 1 1 * (1-t)
  have hD : coneDenominator N t = a+b := by
    simp only [coneDenominator,coneColumn,a,b]
    ring
  have hP : coneProjective N t = a/coneDenominator N t := rfl
  have hOne : 1-coneProjective N t = b/coneDenominator N t := by
    rw [hP,sub_div' (coneDenominator_pos hN ht).ne',one_mul,hD]
    ring
  have hA : (M*N) 0 0*t+(M*N) 0 1*(1-t) = M 0 0*a+M 0 1*b := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two,a,b]
    ring
  have hB : coneDenominator (M*N) t = coneColumn M 0*a+coneColumn M 1*b := by
    simp only [coneDenominator,coneColumn_mul,a,b]
    ring
  have hNE := (coneDenominator_pos hN ht).ne'
  have hResize : coneDenominator M (coneProjective N t) =
      (coneColumn M 0*a+coneColumn M 1*b)/coneDenominator N t := by
    change coneColumn M 0 * coneProjective N t + coneColumn M 1 * (1-coneProjective N t) = _
    rw [hOne,hP]
    ring
  have hn : (M 0 0*coneProjective N t+M 0 1*(1-coneProjective N t)) =
      (M 0 0*a+M 0 1*b)/coneDenominator N t := by rw [hOne,hP]; ring
  have hc : coneColumn M 0*a+coneColumn M 1*b ≠ 0 := by
    simpa only [hB] using (coneDenominator_pos (hM.mul hN) ht).ne'
  calc
    _ = (M 0 0*a + M 0 1*b)/(coneColumn M 0*a+coneColumn M 1*b) := by
      rw [coneProjective,hA,hB]
    _ = _ := by
      change _ = (M 0 0*coneProjective N t+M 0 1*(1-coneProjective N t))/
        coneDenominator M (coneProjective N t)
      rw [hn,hResize]
      field_simp [hNE,hc]

theorem coneProjective_sub {M : ConeMatrix} (hM : PositiveConeMap M) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    coneProjective M b-coneProjective M a =
      (b-a)/(coneDenominator M a*coneDenominator M b) := by
  have hDet := hM.det_one
  rw [Matrix.det_fin_two] at hDet
  have hA := (coneDenominator_pos hM ha).ne'
  have hB := (coneDenominator_pos hM hb).ne'
  unfold coneProjective
  field_simp [hA,hB]
  simp only [coneDenominator,coneColumn]
  linear_combination (b-a)*hDet

def coneIntervalLength (M : ConeMatrix) : ℝ :=
  (coneColumn M 0 * coneColumn M 1)⁻¹

theorem coneIntervalLength_pos {M : ConeMatrix} (hM : PositiveConeMap M) :
    0 < coneIntervalLength M :=
  inv_pos.mpr (mul_pos (zero_lt_one.trans_le (hM.column_ge_one _)) (zero_lt_one.trans_le (hM.column_ge_one _)))

theorem coneIntervalLength_eq {M : ConeMatrix} (hM : PositiveConeMap M) :
    coneIntervalLength M = coneProjective M 1 - coneProjective M 0 := by
  rw [coneProjective_sub hM (by simp) (by simp)]
  norm_num [coneDenominator,coneIntervalLength,one_div]
  ring

theorem coneIntervalLength_one : coneIntervalLength (1 : ConeMatrix) = 1 := by
  norm_num [coneIntervalLength,coneColumn,Matrix.one_apply]

def positiveEndpoint (n : ℕ) : ℝ := 1/2 + 1/(2*(2*(n:ℝ)+1))

def negativeEndpoint (n : ℕ) : ℝ := 1-positiveEndpoint n

private theorem endpoint_pos_mem (n : ℕ) : positiveEndpoint n ∈ Icc (0:ℝ) 1 := by
  have hu : 2 ≤ 2*(2*(n:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := one_div_le_one_div_of_le (by norm_num : 0 < (2:ℝ)) hu
  constructor
  · unfold positiveEndpoint
    positivity
  · unfold positiveEndpoint
    linarith

private theorem endpoint_neg_mem (n : ℕ) : negativeEndpoint n ∈ Icc (0:ℝ) 1 := by
  unfold negativeEndpoint
  have h := endpoint_pos_mem n
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

private theorem coneDigit_two_positive_zero (n : ℕ) :
    coneProjective (coneDigit 2 (true,n)) 0 = positiveEndpoint (n+1) := by
  norm_num [coneProjective,coneDenominator,coneColumn,coneDigit,positiveEndpoint]
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn : (1:ℝ)+(n:ℝ)*2 ≠ 0 := by positivity
  field_simp [hn] <;> ring

private theorem coneDigit_two_positive_one (n : ℕ) :
    coneProjective (coneDigit 2 (true,n)) 1 = positiveEndpoint n := by
  norm_num [coneProjective,coneDenominator,coneColumn,coneDigit,positiveEndpoint]
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn : (1:ℝ)+(n:ℝ)*2 ≠ 0 := by positivity
  ring_nf
  field_simp [hn] <;> ring

private theorem coneDigit_two_negative_zero (n : ℕ) :
    coneProjective (coneDigit 2 (false,n)) 0 = negativeEndpoint n := by
  norm_num [coneProjective,coneDenominator,coneColumn,coneDigit,positiveEndpoint,negativeEndpoint]
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn : (1:ℝ)+(n:ℝ)*2 ≠ 0 := by positivity
  ring_nf
  field_simp [hn] <;> ring

private theorem coneDigit_two_negative_one (n : ℕ) :
    coneProjective (coneDigit 2 (false,n)) 1 = negativeEndpoint (n+1) := by
  norm_num [coneProjective,coneDenominator,coneColumn,coneDigit,positiveEndpoint,negativeEndpoint]
  have h : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn : (1:ℝ)+(n:ℝ)*2 ≠ 0 := by positivity
  field_simp [hn] <;> ring

private theorem positiveEndpoint_limit : Tendsto positiveEndpoint atTop (𝓝 (1/2 : ℝ)) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hN.const_mul_atTop two_pos)
  have hB : Tendsto (fun n : ℕ => 2*(2*(n:ℝ)+1)) atTop atTop := hA.const_mul_atTop two_pos
  have hC : Tendsto (fun n : ℕ => (1:ℝ)/(2*(2*(n:ℝ)+1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hB
  change Tendsto (fun n : ℕ => 1/2 + 1/(2*(2*(n:ℝ)+1))) atTop (𝓝 (1/2:ℝ))
  have hh : Tendsto (fun _ : ℕ => (1/2:ℝ)) atTop (𝓝 (1/2:ℝ)) := tendsto_const_nhds
  simpa only [add_zero] using hh.add hC

private theorem negativeEndpoint_limit : Tendsto negativeEndpoint atTop (𝓝 (1/2 : ℝ)) := by
  change Tendsto (fun n : ℕ => 1 - positiveEndpoint n) atTop (𝓝 (1/2:ℝ))
  have hh : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (1:ℝ)) := tendsto_const_nhds
  convert hh.sub positiveEndpoint_limit using 1
  norm_num

theorem hasSum_coneInterval_children (M : ConeMatrix) (hM : PositiveConeMap M) :
    HasSum (fun d : HeckeDigit => coneIntervalLength (M*coneDigit 2 d)) (coneIntervalLength M) := by
  let φ := coneProjective M
  have hφ := continuousAt_coneProjective hM (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
  have hPos (n : ℕ) :
      coneIntervalLength (M*coneDigit 2 (true,n)) =
        φ (positiveEndpoint n)-φ (positiveEndpoint (n+1)) := by
    let hD := coneDigit_positive_map (le_refl (2:ℝ)) (true,n)
    rw [coneIntervalLength_eq (hM.mul hD),coneProjective_mul hM hD (show (1:ℝ) ∈ Icc 0 1 by simp),
      coneProjective_mul hM hD (show (0:ℝ) ∈ Icc 0 1 by simp),coneDigit_two_positive_one,coneDigit_two_positive_zero]
  have hNeg (n : ℕ) :
      coneIntervalLength (M*coneDigit 2 (false,n)) =
        φ (negativeEndpoint (n+1))-φ (negativeEndpoint n) := by
    let hD := coneDigit_positive_map (le_refl (2:ℝ)) (false,n)
    rw [coneIntervalLength_eq (hM.mul hD),coneProjective_mul hM hD (show (1:ℝ) ∈ Icc 0 1 by simp),
      coneProjective_mul hM hD (show (0:ℝ) ∈ Icc 0 1 by simp),coneDigit_two_negative_one,coneDigit_two_negative_zero]
  have hTelPos (n : ℕ) : (∑ k ∈ Finset.range n, coneIntervalLength (M*coneDigit 2 (true,k))) =
      φ 1-φ (positiveEndpoint n) := by
    induction n with
    | zero => norm_num [positiveEndpoint]
    | succ n ih => rw [Finset.sum_range_succ,ih,hPos]; ring
  have hTelNeg (n : ℕ) : (∑ k ∈ Finset.range n, coneIntervalLength (M*coneDigit 2 (false,k))) =
      φ (negativeEndpoint n)-φ 0 := by
    induction n with
    | zero => norm_num [negativeEndpoint,positiveEndpoint]
    | succ n ih => rw [Finset.sum_range_succ,ih,hNeg]; ring
  have hNonneg (d : HeckeDigit) : 0 ≤ coneIntervalLength (M*coneDigit 2 d) :=
    (coneIntervalLength_pos (hM.mul (coneDigit_positive_map (le_refl (2:ℝ)) d))).le
  have hSPos : HasSum (fun n : ℕ => coneIntervalLength (M*coneDigit 2 (true,n))) (φ 1-φ (1/2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => hNonneg (true,n))]
    simp only [hTelPos]
    exact tendsto_const_nhds.sub (hφ.tendsto.comp positiveEndpoint_limit)
  have hSNeg : HasSum (fun n : ℕ => coneIntervalLength (M*coneDigit 2 (false,n))) (φ (1/2)-φ 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => hNonneg (false,n))]
    simp only [hTelNeg]
    exact (hφ.tendsto.comp negativeEndpoint_limit).sub tendsto_const_nhds
  have hS : Summable (fun d : HeckeDigit => coneIntervalLength (M*coneDigit 2 d)) :=
    (summable_prod_of_nonneg hNonneg).2 ⟨fun b => by cases b; exacts [hSNeg.summable,hSPos.summable],
      Summable.of_finite⟩
  convert hS.hasSum using 1
  rw [hS.tsum_prod,coneIntervalLength_eq hM]
  simp [hSNeg.tsum_eq,hSPos.tsum_eq,φ]

#print axioms hasSum_coneInterval_children

end WP.V5.Spectral.HeckePoincareProof

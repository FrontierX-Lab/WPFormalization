import Papers.WP.Proof.RandomGeometry.V5BCNative.ClassicalLocalConvolution.PowerLaw

/-! The fixed lattice convolution corollary of Asmussen–Foss–Korshunov
(2003), Proposition 9 and Corollary 2, follows here by splitting the two sides
of the convolution and using dominated convergence. The measure entering
the result is the actual sum of the finite product of the original law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.ClassicalLocalConvolution

def natConvolution (μ : Measure ℕ) (K : ℕ) : Measure ℕ :=
  (Measure.pi (fun _ : Fin K => μ)).map (fun c : Fin K → ℕ => ∑ i, c i)

private theorem natSum_measurable (K : ℕ) :
    Measurable (fun c : Fin K → ℕ => ∑ i, c i) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_pi_apply i

private theorem natConvolution_probability (μ : Measure ℕ) [IsProbabilityMeasure μ] (K : ℕ) :
    IsProbabilityMeasure (natConvolution μ K) :=
  (Measure.isProbabilityMeasure_map_iff (natSum_measurable K).aemeasurable).mpr inferInstance

theorem natConvolution_one (μ : Measure ℕ) : natConvolution μ 1 = μ := by
  have hf : (fun c : Fin 1 → ℕ => ∑ i, c i) = fun c => c 0 := by funext c; simp
  rw [natConvolution,hf]
  have h := measurePreserving_funUnique μ (Fin 1)
  convert h.map_eq using 1
  congr 1

private theorem natConvolution_step (μ : Measure ℕ) [IsProbabilityMeasure μ] (K : ℕ) :
    natConvolution μ (K+1) = (μ.prod (natConvolution μ K)).map (fun q : ℕ × ℕ => q.1+q.2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K+1) => ℕ) 0
  let f (q : ℕ × (Fin K → ℕ)) : ℕ := q.1 + ∑ i, q.2 i
  have hE : MeasurePreserving e (Measure.pi (fun _ : Fin (K+1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin K => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (K+1) => μ) 0
  have hF : Measurable f := measurable_fst.add ((natSum_measurable K).comp measurable_snd)
  have heq : (fun c : Fin (K+1) → ℕ => ∑ i, c i) = f ∘ e := by
    funext c
    change (∑ i : Fin (K+1), c i) = c 0 + ∑ i : Fin K, c ((0:Fin (K+1)).succAbove i)
    simp only [Fin.sum_univ_succ,Fin.succAbove_zero]
  have ha : Measurable (fun q : ℕ × ℕ => q.1+q.2) := measurable_fst.add measurable_snd
  have hProd := Measure.map_prod_map μ (Measure.pi (fun _ : Fin K => μ))
    measurable_id (natSum_measurable K)
  rw [Measure.map_id] at hProd
  rw [natConvolution,heq,← Measure.map_map hF e.measurable,hE.map_eq,natConvolution,hProd,
    Measure.map_map ha (measurable_id.prodMap (natSum_measurable K))]
  rfl

private theorem probability_mass_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (∑' n : ℕ, μ {n}) = 1 := by
  have h := lintegral_countable' (μ := μ) (fun _ : ℕ => (1:ℝ≥0∞))
  simpa only [lintegral_one,one_mul,measure_univ] using h.symm

private theorem probability_mass_real (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable (fun n : ℕ => (μ {n}).toReal) ∧ ∑' n : ℕ, (μ {n}).toReal = 1 := by
  refine ⟨ENNReal.summable_toReal (by rw [probability_mass_tsum μ]; exact ENNReal.one_ne_top),?_⟩
  rw [← ENNReal.tsum_toReal_eq (fun a => measure_ne_top μ {a}),probability_mass_tsum μ,
    ENNReal.toReal_one]

private theorem natConvolution_succ_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] (K n : ℕ) :
    (natConvolution μ (K+1) {n}).toReal =
      ∑ k ∈ Finset.range (n+1), (μ {k}).toReal * (natConvolution μ K {n-k}).toReal := by
  let : IsProbabilityMeasure (natConvolution μ K) := natConvolution_probability μ K
  have ha : Measurable (fun q : ℕ × ℕ => q.1+q.2) := measurable_fst.add measurable_snd
  have hS := measurableSet_singleton n
  have hMass : natConvolution μ (K+1) {n} =
      ∑' k : ℕ, if k ≤ n then μ {k} * natConvolution μ K {n-k} else 0 := by
    rw [natConvolution_step,Measure.map_apply ha hS,Measure.prod_apply (hS.preimage ha),lintegral_countable']
    apply tsum_congr
    intro k
    change (natConvolution μ K) {m : ℕ | k+m=n} * μ {k} = _
    by_cases h : k ≤ n
    · have he : {m : ℕ | k+m=n} = {n-k} := by ext m; simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]; omega
      rw [he,ite_eq_left h,mul_comm]
    · have he : {m : ℕ | k+m=n} = ∅ := by ext m; simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]; omega
      rw [he,measure_empty,zero_mul,ite_eq_right h]
  rw [hMass,tsum_eq_sum (s:=Finset.range (n+1)) (fun k hk => ite_eq_right (by
    simp only [Finset.mem_range] at hk
    omega))]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    rw [ite_eq_left hkn,ENNReal.toReal_mul]
  · intro k hk
    have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    rw [ite_eq_left hkn]
    exact ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top (natConvolution μ K) _)

private theorem natConvolution_normalized_power (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p c : ℝ) (hp : p < 0)
    (hReg : Tendsto (fun n : ℕ => (μ {n}).toReal / (n:ℝ)^p) atTop (𝓝 c)) (K : ℕ) :
    Tendsto (fun n : ℕ => (natConvolution μ (K+1) {n}).toReal / (n:ℝ)^p)
      atTop (𝓝 ((K+1:ℕ)*c)) := by
  induction K with
  | zero => simpa only [zero_add,natConvolution_one,Nat.cast_one,one_mul] using hReg
  | succ K ih =>
    let ν := natConvolution μ (K+1)
    let : IsProbabilityMeasure ν := natConvolution_probability μ _
    have hF := probability_mass_real μ
    have hG := probability_mass_real ν
    have h := normalized_power_lattice_convolution (fun n => (μ {n}).toReal)
      (fun n => (ν {n}).toReal) p c ((K+1:ℕ)*c) hp
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hF.1 hG.1 hF.2 hG.2 hReg ih
    rw [show c + (K+1:ℕ)*c = (K+1+1:ℕ)*c by push_cast; ring] at h
    exact h.congr fun n => by rw [natConvolution_succ_mass]

/-- The local convolution of a fixed finite product of an actual probability
law on the naturals with power exponent `-3/2`. An atom at zero is allowed. -/
theorem classical_fixed_local_convolution (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (μ {n}).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (K : ℕ) (hK : 2≤K) :
    Tendsto (fun n : ℕ => (natConvolution μ K {n}).toReal / (μ {n}).toReal)
      atTop (𝓝 (K:ℝ)) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  have hNorm := natConvolution_normalized_power μ (-((3:ℝ)/2)) c (by norm_num) hReg K
  have h := hNorm.div hReg hc.ne'
  rw [mul_div_cancel_right₀ _ hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne' _ _

end WP.V5.ClassicalLocalConvolution

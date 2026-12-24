import Papers.WP.Proof.HigherOrder.V5EndpointGenusScaling

noncomputable section
namespace WP.HigherOrder.V5
open Filter PowerSeries

lemma normalized_zero_instanton_base_sequence_for (G : External.PainleveAnalytic.GIKMData) :
    Analysis.GevreyOneSequence (fun g : ℕ => ((2*g-2:ℕ):ℝ))
      External.normalizedZeroInstanton endpointZ := by
  obtain ⟨D⟩ := External.PainleveAnalytic.exists_cch_data
  obtain ⟨C,B,hC,hB,herr⟩ := normalizedZeroInstanton_endpointZ_gevrey_of_jump G
    (normalizedPainleveJump_gevrey G D)
  refine ⟨C,B,1/16,4,hC,hB,by norm_num,?_⟩
  intro g hg
  have hscale : ((2*g-2:ℕ):ℝ) = 2*(g:ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2*g)]
    push_cast
    ring
  have hgr : (4:ℝ) ≤ g := by exact_mod_cast hg
  have hh : 0 < ((2*g-2:ℕ):ℝ) := by rw [hscale]; linarith
  refine ⟨hh,?_⟩
  intro K hK
  have hwindow : 4*((K+1:ℕ):ℝ) ≤ ((2*g-2:ℕ):ℝ) := by
    change (K:ℝ) ≤ (1/16)*((2*g-2:ℕ):ℝ) at hK
    rw [hscale] at hK ⊢
    push_cast
    linarith
  simpa only [Analysis.inversePowerTruncation,div_eq_mul_inv,inv_pow] using
    herr g (by omega) (K+1) (by omega) hwindow

lemma normalized_zero_instanton_genus_sequence_for (G : External.PainleveAnalytic.GIKMData) :
    Analysis.GevreyOneSequence (fun g : ℕ => (g:ℝ)) External.normalizedZeroInstanton
      actualZeroInstantonGSeries := by
  have he := Analysis.GevreyOneSequence.scale _ _ _ (normalized_zero_instanton_base_sequence_for G)
    (1/2) (by norm_num)
  have hs : Tendsto (fun g : ℕ => (1/2:ℝ)*((2*g-2:ℕ):ℝ)) atTop atTop := by
    have ht := Analysis.scale_add_const_tendsto (fun g : ℕ => (g:ℝ))
      tendsto_natCast_atTop_atTop (-1)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with g hg
    rw [Nat.cast_sub (by omega : 2 ≤ 2*g)]
    push_cast
    ring
  have he' := Analysis.GevreyOneSequence.shift _ _ hs _ he 1
  change Analysis.GevreyOneSequence (fun g : ℕ => (1/2:ℝ)*((2*g-2:ℕ):ℝ)+1)
    External.normalizedZeroInstanton actualZeroInstantonGSeries at he'
  apply Analysis.GevreyOneSequence.congr_scale _ _ _ _ he'
  filter_upwards [eventually_ge_atTop 2] with g hg
  rw [Nat.cast_sub (by omega : 2 ≤ 2*g)]
  push_cast
  ring

end WP.HigherOrder.V5

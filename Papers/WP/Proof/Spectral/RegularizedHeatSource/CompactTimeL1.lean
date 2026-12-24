import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceSpectralAnalytic

/-! Finite-net transfer of the pointwise heat law to expected compact-time
suprema. Supremum measurability follows from continuity and countable density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe v

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory
open scoped _root_.Topology BigOperators ENNReal

theorem measurable_compact_sup {Ω : Type*} [MeasurableSpace Ω]
    (K : Set ℂ) (hK : IsCompact K) (V : Ω → ℂ → ℝ)
    (hM : ∀ z ∈ K, Measurable (fun X => V X z)) (hC : ∀ X, ContinuousOn (V X) K) :
    Measurable (fun X => sSup ((V X) '' K)) := by
  rcases K.eq_empty_or_nonempty with he | hk
  · simp only [he,image_empty]
    exact measurable_const
  let : Nonempty K := hk.to_subtype
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense (α:=K)
  let : Countable D := hD.to_subtype
  have hbb (X : Ω) : BddAbove ((V X) '' K) := (hK.image_of_continuousOn (hC X)).bddAbove
  have hbbD (X : Ω) : BddAbove (range (fun d : D => V X d.val.val)) :=
    (hbb X).mono (by rintro _ ⟨d,rfl⟩; exact mem_image_of_mem _ d.val.property)
  have he (X : Ω) : sSup ((V X) '' K) = ⨆ d : D, V X d.val.val := by
    apply le_antisymm
    · apply csSup_le (hk.image _)
      rintro _ ⟨z,hz,rfl⟩
      have hcl : IsClosed {w : K | V X w ≤ ⨆ d : D, V X d.val.val} :=
        isClosed_le (hC X).domRestrict continuous_const
      have hsub : D ⊆ {w : K | V X w ≤ ⨆ d : D, V X d.val.val} :=
        fun w hw => le_ciSup (hbbD X) ⟨w,hw⟩
      have hall := closure_minimal hsub hcl
      rw [hDense.closure_eq] at hall
      exact hall (show (⟨z,hz⟩ : K) ∈ univ from mem_univ _)
    · change sSup (range (fun d : D => V X d.val.val)) ≤ sSup ((V X) '' K)
      let : Nonempty D := hDense.nonempty.to_subtype
      exact csSup_le_csSup (hbb X) (range_nonempty _)
        (by rintro _ ⟨d,rfl⟩; exact mem_image_of_mem _ d.val.property)
  simp_rw [he]
  exact Measurable.iSup (fun d : D => hM d.val.val d.val.property)

/-- On a compact time set, fixed-time L¹ convergence and a uniformly
integrable Lipschitz envelope yield the true expected supremum law. -/
theorem compact_time_expected_sup_tendsto {Ω : ℕ → Type v} [∀ i, MeasurableSpace (Ω i)]
    (p : ∀ i, Measure (Ω i)) (hP : ∀ᶠ i in atTop, IsProbabilityMeasure (p i))
    (K : Set ℂ) (hK : IsCompact K) (F : ∀ i, Ω i → ℂ → ℂ) (L : ℂ → ℂ)
    (hM : ∀ i z, z ∈ K → Measurable (fun X => F i X z))
    (hI : ∀ z ∈ K, ∀ᶠ i in atTop, Integrable (fun X => F i X z) (p i))
    (hL : ∀ z ∈ K, Tendsto (fun i => ∫ X, dist (F i X z) (L z) ∂p i) atTop (𝓝 0))
    (B : ℝ) (hB : 0 ≤ B)
    (hLip : ∀ᶠ i in atTop, ∃ a : Ω i → ℝ,
      Integrable a (p i) ∧ (∀ X, 0 ≤ a X) ∧ (∫ X, a X ∂p i) ≤ B ∧
      ∀ X z, z ∈ K → ∀ w ∈ K, dist (F i X z) (F i X w) ≤ a X*dist z w) :
    ContinuousOn L K ∧
      (∀ᶠ i in atTop, Integrable (fun X => sSup ((fun z => dist (F i X z) (L z)) '' K)) (p i)) ∧
      Tendsto (fun i => ∫ X, sSup ((fun z => dist (F i X z) (L z)) '' K) ∂p i) atTop (𝓝 0) := by
  classical
  have limLip (z : ℂ) (hz : z ∈ K) (w : ℂ) (hw : w ∈ K) : dist (L z) (L w) ≤ B*dist z w := by
    have ht := ((hL z hz).add (hL w hw)).add_const (B*dist z w)
    rw [zero_add,zero_add] at ht
    apply ge_of_tendsto ht
    filter_upwards [hP,hI z hz,hI w hw,hLip] with i hp hiZ hiW hA
    let _ := hp
    obtain ⟨a,ha,ha0,haB,haL⟩ := hA
    have hzI : Integrable (fun X => dist (F i X z) (L z)) (p i) := by
      simpa only [dist_eq_norm,Pi.sub_apply] using (hiZ.sub (integrable_const (L z))).norm
    have hwI : Integrable (fun X => dist (F i X w) (L w)) (p i) := by
      simpa only [dist_eq_norm,Pi.sub_apply] using (hiW.sub (integrable_const (L w))).norm
    have hzwI : Integrable (fun X => dist (F i X z) (L z)+dist (F i X w) (L w)) (p i) := hzI.add hwI
    have haI : Integrable (fun X => a X*dist z w) (p i) := ha.mul_const _
    have hn := integral_mono (integrable_const (dist (L z) (L w))) (hzwI.add haI) (fun X => by
      change dist (L z) (L w) ≤ dist (F i X z) (L z)+dist (F i X w) (L w)+a X*dist z w
      have h₁ := dist_triangle (L z) (F i X z) (L w)
      have h₂ := dist_triangle (F i X z) (F i X w) (L w)
      rw [dist_comm (L z) (F i X z)] at h₁
      linarith [haL X z hz w hw])
    dsimp only [Pi.add_apply] at hn
    rw [integral_add hzwI haI, integral_add hzI hwI, integral_mul_const] at hn
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hn
    exact hn.trans (by gcongr)
  have hLimit : LipschitzOnWith ⟨B,hB⟩ L K := by
    apply LipschitzOnWith.of_dist_le_mul
    exact limLip
  have hLC := hLimit.continuousOn
  refine ⟨hLC,?_⟩
  rcases K.eq_empty_or_nonempty with he | hk
  · simp only [he,image_empty,Real.sSup_empty,integral_zero]
    exact ⟨Eventually.of_forall (fun _ => integrable_zero _ _ _),tendsto_const_nhds⟩
  let V (i : ℕ) (X : Ω i) (z : ℂ) := dist (F i X z) (L z)
  let Q (i : ℕ) (X : Ω i) := sSup ((V i X) '' K)
  have hnonneg (i : ℕ) (X : Ω i) : 0 ≤ Q i X := Real.sSup_nonneg (by rintro _ ⟨z,_,rfl⟩; exact dist_nonneg)
  have transfer (r : ℝ) (hr : 0 < r) :
      ∃ s : Finset ℂ, (∀ z ∈ s, z ∈ K) ∧ ∀ᶠ i in atTop, Integrable (Q i) (p i) ∧
        (∫ X, Q i X ∂p i) ≤ (∑ z ∈ s, ∫ X, V i X z ∂p i) + (B+B)*r := by
    have hcover : K ⊆ ⋃ z ∈ K, Metric.ball z r := by
      intro z hz
      exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,Metric.mem_ball_self hr⟩⟩
    obtain ⟨s,hs,hs',hcover'⟩ := hK.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hcover
    have hIall : ∀ᶠ i in atTop, ∀ z ∈ hs'.toFinset, Integrable (fun X => V i X z) (p i) := by
      rw [Finset.eventually_all]
      intro z hz
      filter_upwards [hI z (hs (hs'.mem_toFinset.mp hz)),hP] with i hi hp
      let _ := hp
      simpa only [V,dist_eq_norm,Pi.sub_apply] using (hi.sub (integrable_const (L z))).norm
    refine ⟨hs'.toFinset,fun z hz => hs (hs'.mem_toFinset.mp hz),?_⟩
    filter_upwards [hP,hLip,hIall] with i hp hA hsplit
    let _ := hp
    obtain ⟨a,ha,ha0,haB,haL⟩ := hA
    have hVC (X : Ω i) : ContinuousOn (V i X) K := by
      have hLF : LipschitzOnWith ⟨a X,ha0 X⟩ (F i X) K := LipschitzOnWith.of_dist_le_mul (haL X)
      simp only [V,dist_eq_norm]
      exact (hLF.continuousOn.sub hLC).norm
    have hVM (z : ℂ) (hz : z ∈ K) : Measurable (fun X => V i X z) :=
      (hM i z hz).dist measurable_const
    have hQ := measurable_compact_sup K hK (V i) hVM hVC
    have hab : Integrable (fun X => (a X+B)*r) (p i) := (ha.add (integrable_const B)).mul_const r
    have hsum : Integrable (fun X => ∑ z ∈ hs'.toFinset,V i X z) (p i) := by
      exact integrable_finsetSum _ (fun z hz => hsplit z hz)
    have hbound (X : Ω i) : Q i X ≤ (∑ z ∈ hs'.toFinset,V i X z)+(a X+B)*r := by
      apply csSup_le (hk.image _)
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨w,hw,hd⟩ := mem_iUnion.mp (hcover' hz) |>.imp fun w hw => mem_iUnion.mp hw
      have hwr : dist z w < r := hd
      have hz' := haL X z hz w (hs hw)
      have hL' := limLip w (hs hw) z hz
      rw [dist_comm w z] at hL'
      have hTri := dist_triangle (F i X z) (F i X w) (L z)
      have hTri' := dist_triangle (F i X w) (L w) (L z)
      have hle : V i X z ≤ V i X w+(a X+B)*r := by
        change dist (F i X z) (L z) ≤ dist (F i X w) (L w)+(a X+B)*r
        have hmul := mul_le_mul_of_nonneg_left hwr.le (add_nonneg (ha0 X) hB)
        linarith
      refine hle.trans (add_le_add ?_ le_rfl)
      exact Finset.single_le_sum (fun _ _ => dist_nonneg) (hs'.mem_toFinset.mpr hw)
    have hQI := (hsum.add hab).mono' hQ.aestronglyMeasurable (ae_of_all _ (fun X => by
      change ‖Q i X‖ ≤ (∑ z ∈ hs'.toFinset,V i X z)+(a X+B)*r
      rw [Real.norm_eq_abs,abs_of_nonneg (hnonneg i X)]
      exact hbound X))
    refine ⟨hQI,?_⟩
    have hInt := integral_mono hQI (hsum.add hab) hbound
    dsimp only [Pi.add_apply] at hInt
    rw [integral_add hsum hab,integral_finsetSum _ (fun z hz => hsplit z hz),
      integral_mul_const,integral_add ha (integrable_const B)] at hInt
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hInt
    exact hInt.trans (by gcongr)
  obtain ⟨s,hs,hfun⟩ := transfer 1 one_pos
  refine ⟨hfun.mono (fun _ h => h.1),?_⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := ε / (4*(B+1))
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨s,hs,hfun⟩ := transfer r hr
  have hsum : Tendsto (fun i => ∑ z ∈ s, ∫ X, V i X z ∂p i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum s (fun z hz => hL z (hs z hz)))
  filter_upwards [hfun,hsum.eventually_lt_const (show 0 < ε/2 by positivity)] with i hi his
  have hnr : 0 ≤ ∫ X, Q i X ∂p i := integral_nonneg (hnonneg i)
  change dist (∫ X, Q i X ∂p i) 0 < ε
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hnr]
  have hbr : (B+B)*r ≤ ε/2 := by
    dsimp [r]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4*(B+1))).mpr
    nlinarith
  linarith [hi.2]

end WP.V5.Stage1.RegularizedHeat

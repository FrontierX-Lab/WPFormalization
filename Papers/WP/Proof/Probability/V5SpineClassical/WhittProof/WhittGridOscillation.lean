import Papers.WP.Proof.Probability.V5SpineClassical.J1Opens
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.WindowMaximalTail
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.WhittRowData

/-! The actual uniform-grid oscillation is small in probability. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset SpineClassicalProposal
open scoped Topology ENNReal

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]

private def gridRowIndex (m n : ℕ) (j : Fin (m+2)) : ℕ := scaledWhittIndex n (gridTime m j).val

private lemma gridRowIndex_succ_le (m n : ℕ) (j : Fin (m+1)) :
    gridRowIndex m n j.castSucc ≤ gridRowIndex m n j.succ := by
  unfold gridRowIndex
  apply scaledWhittIndex_mono
  change (j.val:ℝ)/((m+1:ℕ):ℝ) ≤ ((j.val+1:ℕ):ℝ)/((m+1:ℕ):ℝ)
  exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)

private lemma gridRowIndex_le (m n : ℕ) (j : Fin (m+2)) : gridRowIndex m n j ≤ n+1 := by
  rw [← scaledWhittIndex_one n]
  exact scaledWhittIndex_mono n (gridTime m j).property.2

/-- Some row position between consecutive actual grid points differs from
its left endpoint by at least the given amount. -/
def gridRowOscillationEvent (M : (n : ℕ) → ℕ → Ω n → ℝ) (m n : ℕ) (a : ℝ) : Set (Ω n) :=
  {ω | ∃ j : Fin (m+1), ∃ k, gridRowIndex m n j.castSucc ≤ k ∧ k ≤ gridRowIndex m n j.succ ∧
    a ≤ |M n k ω-M n (gridRowIndex m n j.castSucc) ω|}

private theorem bounded_whitt_grid_oscillation
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (Y : (n : ℕ) → ℕ → Ω n → ℝ) (hYM : ∀ n, Martingale (Y n) (F n) (μ n))
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hJump : ∀ n i ω, |rowIncrement (Y n) i ω| ≤ r n)
    (v : ℝ) (hv : 0 ≤ v)
    (hV : ∀ t ∈ Icc (0:ℝ) 1, RowConcentrates μ (fun n =>
      rowOptionalBracket (Y n) (scaledWhittIndex n t)) (v*t))
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (μ n).real (gridRowOscillationEvent Y m n a) < ε := by
  let c := a^2/(8*(v+2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hLim : Tendsto (fun m : ℕ => 2*((m+1:ℕ):ℝ)*Real.exp (-c*((m+1:ℕ):ℝ))) atTop (𝓝 0) := by
    have hNat : Tendsto (fun m : ℕ => ((m+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (hNat.const_mul_atTop hc)).const_mul (2/c)
    simp only [Function.comp_def,pow_one,mul_zero] at hh
    convert hh using 1
    funext m
    rw [← neg_mul]
    field_simp [hc.ne']
  filter_upwards [hLim.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity))] with m hm
  let b := (v+2)/((m+1:ℕ):ℝ)
  let θ := a/(4*b)
  have hb : 0 < b := by dsimp [b]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let Bad (n : ℕ) (j : Fin (m+2)) : Set (Ω n) :=
    {ω | 1/((m+1:ℕ):ℝ) <
      |rowOptionalBracket (Y n) (gridRowIndex m n j) ω-v*(gridTime m j).val|}
  have hBad (j : Fin (m+2)) : Tendsto (fun n => (μ n).real (Bad n j)) atTop (𝓝 0) :=
    hV (gridTime m j).val (gridTime m j).property _ (by positivity)
  have hSum : Tendsto (fun n => ∑ j,(μ n).real (Bad n j)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum univ (fun j _ => hBad j)
  have hSmallθ : Tendsto (fun n => θ*r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr₀.const_mul θ
  filter_upwards [hSum.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity)),
    hSmallθ.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))] with n hSumN hScale
  let S (j : Fin (m+1)) := gridRowIndex m n j.castSucc
  let T (j : Fin (m+1)) := gridRowIndex m n j.succ
  let W (j : Fin (m+1)) : Set (Ω n) := {ω |
    rowOptionalBracket (Y n) (S j+(T j-S j)) ω-rowOptionalBracket (Y n) (S j) ω ≤ b ∧
      ∃ i ≤ T j-S j, a ≤ |Y n (S j+i) ω-Y n (S j) ω|}
  have hST (j : Fin (m+1)) : S j ≤ T j := gridRowIndex_succ_le _ _ j
  have hE : gridRowOscillationEvent Y m n a ⊆ (⋃ j, Bad n j) ∪ (⋃ j, W j) := by
    intro ω hω
    by_cases h : ω ∈ ⋃ j,Bad n j
    · exact Or.inl h
    · apply Or.inr
      obtain ⟨j,k,hsk,hkt,hv⟩ := hω
      change S j ≤ k at hsk
      change k ≤ T j at hkt
      apply mem_iUnion.mpr
      refine ⟨j,?_,k-S j,Nat.sub_le_sub_right hkt _,?_⟩
      · have h0 : |rowOptionalBracket (Y n) (S j) ω-v*(gridTime m j.castSucc).val| ≤ 1/((m+1:ℕ):ℝ) :=
          le_of_not_gt (fun h' => h (mem_iUnion.mpr ⟨j.castSucc,h'⟩))
        have h1 : |rowOptionalBracket (Y n) (T j) ω-v*(gridTime m j.succ).val| ≤ 1/((m+1:ℕ):ℝ) :=
          le_of_not_gt (fun h' => h (mem_iUnion.mpr ⟨j.succ,h'⟩))
        have he : v*(gridTime m j.succ).val-v*(gridTime m j.castSucc).val = v/((m+1:ℕ):ℝ) := by
          change v*(((j.val+1:ℕ):ℝ)/((m+1:ℕ):ℝ)) - v*((j.val:ℝ)/((m+1:ℕ):ℝ)) = _
          push_cast
          ring
        rw [Nat.add_sub_of_le (hST j)]
        have hDen : b = v/((m+1:ℕ):ℝ)+1/((m+1:ℕ):ℝ)+1/((m+1:ℕ):ℝ) := by
          dsimp only [b]
          rw [add_div]
          ring
        rw [hDen]
        linarith only [(abs_le.mp h0).1,(abs_le.mp h1).2,he]
      · rwa [Nat.add_sub_of_le hsk]
  have hDecay : Real.exp (-(θ*a-2*θ^2*b)) = Real.exp (-c*((m+1:ℕ):ℝ)) := by
    congr 1
    dsimp only [θ,b,c]
    field_simp [show v+2 ≠ 0 by positivity]
    ring
  have hBlock (j : Fin (m+1)) : (μ n).real (W j) ≤ 2*Real.exp (-c*((m+1:ℕ):ℝ)) := by
    rw [← hDecay]
    exact martingale_window_maximal_exponential_tail (hYM n) (S j) (T j-S j) θ (r n) a b
      hθ.le (hr n) hScale.le (fun i _ ω => hJump n (S j+i) ω)
  have hUpper := (measureReal_mono hE (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_iUnion_fintype_le (Bad n))
      ((measureReal_iUnion_fintype_le W).trans (sum_le_sum fun j _ => hBlock j))))
  have hFin : (∑ _j : Fin (m+1), (2:ℝ)*Real.exp (-c*((m+1:ℕ):ℝ))) =
      2*((m+1:ℕ):ℝ)*Real.exp (-c*((m+1:ℕ):ℝ)) := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hFin] at hUpper
  linarith only [hUpper,hSumN,hm]

/-- The actual scaled Whitt row oscillates by less than a threshold
between consecutive grid times, outside an event of arbitrarily small law. -/
theorem whitt_grid_oscillation
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (D : (n : ℕ) → ℕ → Ω n → ℝ)
    (hM : ∀ n, Martingale (fun k ω => ∑ i ∈ range k,D n i ω) (F n) (μ n))
    (σ : ℝ) (hJint : ∀ n, Integrable (scaledMaxJump (D n) n 1) (μ n))
    (hJlim : Tendsto (fun n => ∫ ω,scaledMaxJump (D n) n 1 ω ∂μ n) atTop (𝓝 0))
    (hV : ∀ t : ℝ, 0 < t → WP.Probability.LawConverges μ (fun n => scaledBracket (D n) n t)
      (Measure.dirac ()) (fun _ : Unit => σ^2*t))
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (μ n).real (gridRowOscillationEvent (fun n => scaledWhittRow (D n) n) m n a) < ε := by
  let M (n : ℕ) := scaledWhittRow (D n) n
  let J (n : ℕ) := scaledMaxJump (D n) n 1
  obtain ⟨r,Y,E,hr₀,hr,hYM,_,hYjump,_,hE₀,hErr,hA,hB⟩ :=
    exists_bounded_row_approximation μ F M (fun n => martingale_scaledWhittRow (D n) n (hM n))
      (fun n => n+1) (fun n => scaledWhittRow_zero (D n) n) J hJint
      (fun n ω => (scaledWhittRow_max_jump (D n) n ω).1)
      (fun n i hi ω => (scaledWhittRow_max_jump (D n) n ω).2 i hi) hJlim
  have hYV (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      RowConcentrates μ (fun n => rowOptionalBracket (Y n) (scaledWhittIndex n t)) (σ^2*t) := by
    have hK (n : ℕ) : scaledWhittIndex n t ≤ n+1 :=
      (scaledWhittIndex_mono n ht.2).trans_eq (scaledWhittIndex_one n)
    exact optional_bracket_concentration_transfer μ M Y (fun n => scaledWhittIndex n t)
      (σ^2*t) r J E hr₀ hE₀ (fun n ω h => (hErr n ω h _ (hK n)).2) hA hB
      (whitt_optional_bracket_concentrates μ F D hM σ t ht.1 hV)
  let Bad (n : ℕ) : Set (Ω n) := {ω | r n < J n ω} ∪ {ω | a/4 < E n ω}
  have hBad : Tendsto (fun n => (μ n).real (Bad n)) atTop (𝓝 0) :=
    measureReal_union_tendsto_zero μ _ _ hA (hB (a/4) (by positivity))
  have hb := bounded_whitt_grid_oscillation μ F Y hYM (fun n => 2*r n)
    (fun n => mul_nonneg (by norm_num) (hr n).le) (by simpa only [mul_zero] using hr₀.const_mul 2)
    hYjump (σ^2) (sq_nonneg σ) hYV (a/2) (ε/2) (by positivity) (by positivity)
  filter_upwards [hb] with m hm
  filter_upwards [hm,hBad.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity))] with n hn hn'
  have hSub : gridRowOscillationEvent M m n a ⊆ gridRowOscillationEvent Y m n (a/2) ∪ Bad n := by
    intro ω hω
    by_cases h : ω ∈ Bad n
    · exact Or.inr h
    apply Or.inl
    obtain ⟨j,k,h0,h1,hk⟩ := hω
    have hA' : J n ω ≤ r n := le_of_not_gt (fun h' => h (Or.inl h'))
    have hB' : E n ω ≤ a/4 := le_of_not_gt (fun h' => h (Or.inr h'))
    let s := gridRowIndex m n j.castSucc
    have hS' := (hErr n ω hA' s (gridRowIndex_le m n j.castSucc)).1
    have hK' := (hErr n ω hA' k (h1.trans (gridRowIndex_le m n j.succ))).1
    refine ⟨j,k,h0,h1,?_⟩
    change a/2 ≤ |Y n k ω-Y n s ω|
    change a ≤ |M n k ω-M n s ω| at hk
    have he : M n k ω-M n s ω =
        -(Y n k ω-M n k ω)+(Y n k ω-Y n s ω)+(Y n s ω-M n s ω) := by ring
    rw [he] at hk
    have hh : |-(Y n k ω-M n k ω)+(Y n k ω-Y n s ω)+(Y n s ω-M n s ω)| ≤
        |Y n k ω-M n k ω|+|Y n k ω-Y n s ω|+|Y n s ω-M n s ω| := by
      refine (abs_add_le (-(Y n k ω-M n k ω)+(Y n k ω-Y n s ω)) (Y n s ω-M n s ω)).trans ?_
      refine add_le_add ?_ le_rfl
      simpa only [abs_neg] using abs_add_le (-(Y n k ω-M n k ω)) (Y n k ω-Y n s ω)
    linarith only [hk,hh,hK',hS',hB']
  have hh := (measureReal_mono (μ := μ n) hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  change (μ n).real (gridRowOscillationEvent M m n a) < ε
  linarith only [hh,hn,hn']

lemma measurableSet_gridRowOscillationEvent
    (M : (n : ℕ) → ℕ → Ω n → ℝ) (hM : ∀ n k, Measurable (M n k))
    (m n : ℕ) (a : ℝ) : MeasurableSet (gridRowOscillationEvent M m n a) := by
  have he : gridRowOscillationEvent M m n a = ⋃ j : Fin (m+1), ⋃ k : ℕ,
      {ω | gridRowIndex m n j.castSucc ≤ k} ∩ {ω | k ≤ gridRowIndex m n j.succ} ∩
        {ω | a ≤ |M n k ω-M n (gridRowIndex m n j.castSucc) ω|} := by
    ext ω
    simp only [gridRowOscillationEvent, mem_setOf_eq,mem_iUnion,mem_inter_iff,and_assoc]
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    ((MeasurableSet.const _).inter (MeasurableSet.const _)).inter
      (measurableSet_le measurable_const ((hM n k).sub (hM n _)).abs)

/-- Compare an exact Whitt sample path with its uniform-grid sampling
using the identity time change, including the preserved right endpoint. -/
theorem whitt_grid_error_le (D : (n : ℕ) → ℕ → Ω n → ℝ)
    (X : (n : ℕ) → Ω n → Path)
    (hRead : ∀ n ω t, (X n ω).val t = scaledSum (D n) n t.val ω)
    (m n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (ω : Ω n) (hω : ω ∉ gridRowOscillationEvent (fun n => scaledWhittRow (D n) n) m n a) :
    j1EDist (X n ω) (uniformGridPath m (X n ω)) ≤ ENNReal.ofReal a := by
  refine (iInf_le (fun τ => max (clockError τ)
    (matchingError (X n ω) (uniformGridPath m (X n ω)) τ)) (OrderIso.refl Time)).trans ?_
  simp only [clockError,matchingError,OrderIso.refl_apply,edist_self,iSup_const,zero_max]
  apply iSup_le
  intro t
  rw [uniformGridPath_val,edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  let j := gridIndex m t
  let d : ℝ := ((m+1:ℕ):ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hT : 0 ≤ d*t.val := mul_nonneg hd.le t.property.1
  have hj : j.val = ⌊d*t.val⌋₊ := rfl
  change |(X n ω).val t-(X n ω).val (gridTime m j)| ≤ a
  by_cases h : j.val = m+1
  · have ht : t.val = 1 := by
      have hFloor : m+1 ≤ ⌊d*t.val⌋₊ := by rw [← hj,h]
      have hReal : d ≤ d*t.val := (Nat.le_floor_iff hT).mp hFloor
      exact le_antisymm t.property.2 (by
        have hDiv : d/d ≤ t.val := (div_le_iff₀ hd).mpr (by rwa [mul_comm])
        rwa [div_self hd.ne'] at hDiv)
    have he : gridTime m j = t := by
      apply Subtype.ext
      change (j.val:ℝ)/d = t.val
      rw [ht,h]
      exact div_self hd.ne'
    rw [he,sub_self,abs_zero]
    exact ha
  · have hLt : j.val < m+1 := by have := j.isLt; omega
    let i : Fin (m+1) := ⟨j.val,hLt⟩
    have hi : i.castSucc = j := Fin.ext rfl
    have hLeft : (gridTime m i.castSucc).val ≤ t.val := by
      change (j.val:ℝ)/d ≤ t.val
      rw [hj,div_le_iff₀ hd]
      simpa only [mul_comm t.val d] using Nat.floor_le hT
    have hRight : t.val ≤ (gridTime m i.succ).val := by
      change t.val ≤ ((j.val+1:ℕ):ℝ)/d
      rw [le_div_iff₀ hd,mul_comm,hj,Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one (d*t.val)).le
    rw [hRead,hRead,← scaledWhittRow_at_time,← scaledWhittRow_at_time,← hi]
    apply le_of_lt
    apply lt_of_not_ge
    intro hLarge
    exact hω ⟨i,scaledWhittIndex n t.val,scaledWhittIndex_mono n hLeft,
      scaledWhittIndex_mono n hRight,hLarge⟩

end WP.Probability.SpineClassical

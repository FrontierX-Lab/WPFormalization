import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! The ordinary quantile/transport input of the Brownian appendix. Actual
conditional area samples on BC surfaces are not assumed or constructed here. -/
noncomputable section
namespace WP.V5.Brownian.Classical
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

/-- Literal Lebesgue probability on [0,1], without an unspecified uniform sample. -/
def uniformUnitInterval : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by simp⟩⟩

/-- The generalized inverse on the known compact support. The value at u=0 is
zero, a null endpoint under the literal uniform probability. -/
def unitIntervalQuantile (q : ProbabilityMeasure ℝ) (u : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Icc 0 1 ∧ u ≤ cdf q.toMeasure t}

private theorem supported_cdf_one (q : ProbabilityMeasure ℝ)
    (hq : q.toMeasure (Icc 0 1) = 1) : q.toMeasure (Iic 1) = 1 := by
  apply le_antisymm prob_le_one
  exact hq.symm.trans_le (measure_mono inter_subset_right)

/-- The generalized inverse attains the bottom of the original closed
probability superlevel set. -/
theorem unitIntervalQuantile_spec (q : ProbabilityMeasure ℝ)
    (hq : q.toMeasure (Icc 0 1) = 1) (u : ℝ) (hu : u ≤ 1) :
    unitIntervalQuantile q u ∈ Icc (0 : ℝ) 1 ∧
      u ≤ cdf q.toMeasure (unitIntervalQuantile q u) := by
  let F := cdf q.toMeasure
  let A (u : ℝ) := {t : ℝ | t ∈ Icc 0 1 ∧ u ≤ F t}
  have hOne := supported_cdf_one q hq
  have hFone : F 1 = 1 := by
    dsimp only [F]
    rw [cdf_eq_real,measureReal_def,hOne,ENNReal.toReal_one]
  have hNE (u : ℝ) (hu : u ≤ 1) : (A u).Nonempty :=
    ⟨1,⟨by norm_num,le_rfl⟩,by simpa only [hFone] using hu⟩
  have hBD (u : ℝ) : BddBelow (A u) := ⟨0,fun _ ht => ht.1.1⟩
  have hClosed (u : ℝ) : IsClosed (A u) := by
    apply isClosed_Icc.inter
    change IsClosed ({t : ℝ | u ≤ F t} : Set ℝ)
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : F x < u := lt_of_not_ge hx
    have hright : Tendsto F (𝓝[>] x) (𝓝 (F x)) :=
      (F.right_continuous x).mono (Ioi_subset_Ici_self)
    obtain ⟨y,hy,hxy⟩ := ((hright.eventually (eventually_lt_nhds hx')).and self_mem_nhdsWithin).exists
    exact mem_of_superset (Iio_mem_nhds hxy) fun z hz =>
      not_le_of_gt ((F.mono hz.le).trans_lt hy)
  exact (hClosed u).csInf_mem (hNE u hu) (hBD u)

/-- On the supported physical interval the inverse comparison recovers the
literal cumulative distribution. -/
theorem unitIntervalQuantile_le_iff (q : ProbabilityMeasure ℝ)
    (hq : q.toMeasure (Icc 0 1) = 1) {u t : ℝ} (hu : u ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    unitIntervalQuantile q u ≤ t ↔ u ≤ cdf q.toMeasure t := by
  constructor
  · intro h
    exact (unitIntervalQuantile_spec q hq u hu).2.trans ((cdf q.toMeasure).mono h)
  · intro h
    exact csInf_le (⟨0,fun _ hz => hz.1.1⟩ :
      BddBelow {z : ℝ | z ∈ Icc 0 1 ∧ u ≤ cdf q.toMeasure z}) ⟨ht,h⟩

/-- Generalized-inverse coupling has the required actual target law. -/
theorem unitIntervalQuantile_hasLaw (q : ProbabilityMeasure ℝ)
    (hq : q.toMeasure (Icc 0 1) = 1) :
    HasLaw (unitIntervalQuantile q) q.toMeasure uniformUnitInterval.toMeasure := by
  let F := cdf q.toMeasure
  let A (u : ℝ) := {t : ℝ | t ∈ Icc 0 1 ∧ u ≤ F t}
  have hOne := supported_cdf_one q hq
  have hInf (u : ℝ) (hu : u ≤ 1) : unitIntervalQuantile q u ∈ A u :=
    unitIntervalQuantile_spec q hq u hu
  have hNE (u : ℝ) (hu : u ≤ 1) : (A u).Nonempty := ⟨_,hInf u hu⟩
  have hBD (u : ℝ) : BddBelow (A u) := ⟨0,fun _ ht => ht.1.1⟩
  let clamp (u : ℝ) := min 1 (max 0 u)
  have hmono : Monotone (fun u => unitIntervalQuantile q (clamp u)) := by
    intro u v huv
    have h : clamp u ≤ clamp v := min_le_min_left _ (max_le_max_left _ huv)
    apply csInf_le_csInf (hBD _) (hNE _ (min_le_left ..))
    exact fun _ ht => ⟨ht.1,h.trans ht.2⟩
  have hAEM : AEMeasurable (unitIntervalQuantile q) uniformUnitInterval.toMeasure := by
    apply hmono.measurable.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with u hu
    dsimp only [clamp]
    rw [max_eq_right hu.1,min_eq_right hu.2]
  refine ⟨hAEM,?_⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply_of_aemeasurable hAEM measurableSet_Iic]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hset : (unitIntervalQuantile q ⁻¹' Iic t) =ᵐ[uniformUnitInterval.toMeasure] Iic (F t) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
        with u hu
      exact propext (unitIntervalQuantile_le_iff q hq hu.2 ht)
    rw [measure_congr hset]
    change (volume.restrict (Icc (0 : ℝ) 1)) (Iic (F t)) = _
    rw [Measure.restrict_apply measurableSet_Iic]
    have he : Iic (F t) ∩ Icc 0 1 = Icc 0 (F t) := by
      ext x
      constructor
      · rintro ⟨h,hl,_⟩
        exact ⟨hl,h⟩
      · rintro ⟨hl,h⟩
        exact ⟨h,hl,h.trans (cdf_le_one _ _)⟩
    rw [he,Real.volume_Icc,sub_zero]
    exact ofReal_cdf q.toMeasure t
  · by_cases h0 : t < 0
    · have hset : (unitIntervalQuantile q ⁻¹' Iic t) =ᵐ[uniformUnitInterval.toMeasure] (∅ : Set ℝ) := by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
          with u hu
        have hq' := (hInf u hu.2).1.1
        have hf : ¬ unitIntervalQuantile q u ≤ t := fun ht' => (not_lt_of_ge (hq'.trans ht')) h0
        simp [hf]
      rw [measure_congr hset,measure_empty]
      have hc : q.toMeasure (Icc (0 : ℝ) 1)ᶜ = 0 := by
        rw [prob_compl_eq_one_sub measurableSet_Icc,hq,tsub_self]
      apply le_antisymm bot_le
      have hs : Iic t ⊆ (Icc (0 : ℝ) 1)ᶜ := by
        intro x hx hy
        exact (not_lt_of_ge hy.1) (hx.trans_lt h0)
      exact (measure_mono hs).trans_eq hc
    · have h1 : 1 ≤ t := le_of_not_gt (fun hh => ht ⟨le_of_not_gt h0,hh.le⟩)
      have hset : (unitIntervalQuantile q ⁻¹' Iic t) =ᵐ[uniformUnitInterval.toMeasure] (univ : Set ℝ) := by
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
          with u hu
        have hf := (hInf u hu.2).1.2.trans h1
        simp [hf]
      rw [measure_congr hset,measure_univ]
      exact le_antisymm prob_le_one (hOne.symm.trans_le (measure_mono (Iic_subset_Iic.mpr h1))) |>.symm

private theorem uniformUnitInterval_cdf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    cdf uniformUnitInterval.toMeasure t = t := by
  rw [cdf_eq_real,measureReal_def]
  change ((volume.restrict (Icc (0 : ℝ) 1)) (Iic t)).toReal = _
  rw [Measure.restrict_apply measurableSet_Iic]
  have he : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext x
    change (x ≤ t ∧ 0 ≤ x ∧ x ≤ 1) ↔ (0 ≤ x ∧ x ≤ t)
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  rw [he, Real.volume_Icc,sub_zero, ENNReal.toReal_ofReal ht.1]

private theorem unitIntervalQuantile_displacement_strict (q : ProbabilityMeasure ℝ)
    (hq : q.toMeasure (Icc 0 1) = 1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) (h : ∀ t ∈ Icc (0 : ℝ) 1, |cdf q.toMeasure t - t| < ε) :
    |unitIntervalQuantile q u - u| ≤ ε := by
  let t := unitIntervalQuantile q u
  obtain ⟨ht, hF⟩ := unitIntervalQuantile_spec q hq u hu.2
  have hLower : -ε ≤ t - u := by
    have hh := (abs_lt.mp (h t ht)).2
    change u ≤ cdf q.toMeasure t at hF
    linarith
  have hUpper : t - u ≤ ε := by
    by_cases huε : u + ε ≤ 1
    · have hh : u + ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1],huε⟩
      have hCDF := (abs_lt.mp (h (u + ε) hh)).1
      have he := (unitIntervalQuantile_le_iff q hq hu.2 hh).mpr (by linarith)
      change t ≤ u + ε at he
      linarith
    · have hT : t ≤ 1 := ht.2
      linarith [lt_of_not_ge huε]
  exact abs_le.mpr ⟨hLower,hUpper⟩

/-- The precise compact-support weak-to-uniform-CDF/quantile statement. This is
applied conditionally in the paper only after its actual random laws are built. -/
theorem uniform_cdf_quantile_convergence (q : ℕ → ProbabilityMeasure ℝ)
    (hq : ∀ n, (q n).toMeasure (Icc 0 1) = 1)
    (hweak : Tendsto q atTop (𝓝 uniformUnitInterval)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, |cdf (q n).toMeasure t - t| < ε) ∧
    TendstoInMeasure uniformUnitInterval.toMeasure
      (fun n u => unitIntervalQuantile (q n) u) atTop (fun u : ℝ => u) := by
  have pointwise (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => cdf (q n).toMeasure t) atTop (𝓝 t) := by
    have hNull : uniformUnitInterval.toMeasure (frontier (Iic t)) = 0 := by
      rw [frontier_Iic]
      change (volume.restrict (Icc (0 : ℝ) 1)) {t} = 0
      exact measure_singleton _
    have hμ := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hNull
    have hReal := (ENNReal.tendsto_toReal (measure_ne_top uniformUnitInterval.toMeasure (Iic t))).comp hμ
    simpa only [Function.comp_def,← measureReal_def,← cdf_eq_real,uniformUnitInterval_cdf t ht] using hReal
  have hUniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      ∀ t ∈ Icc (0 : ℝ) 1, |cdf (q n).toMeasure t - t| < ε := by
    obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε + 1)
    have hN₀ : 0 < (N : ℝ) := by linarith [div_pos (show (0 : ℝ) < 2 by norm_num) hε]
    let edge (k : ℕ) : ℝ := ((min k N : ℕ) : ℝ) / N
    have hStep : 1 / (N : ℝ) < ε / 2 := by
      apply (div_lt_iff₀ hN₀).mpr
      have hh := (div_lt_iff₀ hε).mp (show 2 / ε < (N : ℝ) by linarith)
      linarith
    have hEdge (k : ℕ) : edge k ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by dsimp [edge]; positivity, (div_le_one hN₀).mpr ?_⟩
      exact_mod_cast min_le_right k N
    have hEnd : edge N = 1 := by simp [edge,hN₀.ne']
    have hStart : edge 0 = 0 := by simp [edge]
    have hEvent : ∀ᶠ n in atTop, ∀ k : Fin (N+1), |cdf (q n).toMeasure (edge k.val) - edge k.val| < ε / 2 := by
      apply Filter.eventually_all.mpr
      intro k
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (pointwise (edge k.val) (hEdge k.val)))
        (ε / 2) (by positivity)
    filter_upwards [hEvent] with n hn
    intro t ht
    by_cases ht₀ : t = 0
    · have he : edge ((0 : Fin (N+1)).val) = t := by simp [hStart,ht₀]
      exact (he ▸ hn (0 : Fin (N+1))).trans (by linarith)
    have hExists : ∃ k : ℕ, t ≤ edge k := ⟨N,hEnd.symm ▸ ht.2⟩
    let k := Nat.find hExists
    have hkN : k ≤ N := Nat.find_min' hExists (hEnd.symm ▸ ht.2)
    have hk₀ : 0 < k := by
      by_contra! hp
      have he : k = 0 := by omega
      have hFound : t ≤ edge k := Nat.find_spec hExists
      have hz : t ≤ 0 := by simpa only [he,hStart] using hFound
      exact ht₀ (le_antisymm hz ht.1)
    let j := k - 1
    have hjk : j+1 = k := Nat.sub_add_cancel hk₀
    have hjN : j ≤ N := by omega
    have hj : edge j ≤ t := (lt_of_not_ge (Nat.find_min hExists (by omega : j < k))).le
    have hk : t ≤ edge k := Nat.find_spec hExists
    have hd : edge k - edge j = 1 / (N : ℝ) := by
      rw [← hjk]
      dsimp [edge]
      rw [min_eq_left (show j+1 ≤ N by omega),min_eq_left hjN,Nat.cast_add,Nat.cast_one]
      ring
    have ha := abs_lt.mp (hn ⟨j,by omega⟩)
    have hb := abs_lt.mp (hn ⟨k,by omega⟩)
    have hC₁ := (cdf (q n).toMeasure).mono hj
    have hC₂ := (cdf (q n).toMeasure).mono hk
    exact abs_lt.mpr ⟨by linarith [ha.1],by linarith [hb.2]⟩
  refine ⟨hUniform,?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [hUniform (ε / 2) (by positivity)] with n hUnif
  symm
  rw [← measure_empty (μ := uniformUnitInterval.toMeasure)]
  apply measure_congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
    with u hu
  have h := unitIntervalQuantile_displacement_strict (q n) (hq n) u hu (ε / 2) (by positivity) hUnif
  have hHalf : ε / 2 < ε := by linarith only [hε]
  change (ε ≤ ‖unitIntervalQuantile (q n) u - u‖) = False
  rw [Real.norm_eq_abs]
  exact eq_false (not_le_of_gt (h.trans_lt hHalf))

/-- Equal finite marginals in the same actual ambient metric space. The bound
uses full finite measures and an actual product coupling, not normalized masses. -/
theorem finite_measure_transport_prokhorov {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γ : Measure (E × E)) [IsFiniteMeasure γ]
    (hfst : γ.map Prod.fst = μ) (hsnd : γ.map Prod.snd = ν)
    (ε : ℝ) (hε : 0 < ε)
    (hbad : γ {p | ε < dist p.1 p.2} ≤ ENNReal.ofReal ε) :
    levyProkhorovDist μ ν ≤ ε := by
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  apply levyProkhorovEDist_le_of_forall
  intro δ A hεδ hδ hA
  have hεδ' : ε < δ.toReal := by
    have hpos := ENNReal.toReal_pos (ne_of_gt (pos_of_gt hεδ)) hδ.ne
    apply (ENNReal.ofReal_lt_ofReal_iff hpos).mp
    simpa only [ENNReal.ofReal_toReal hδ.ne] using hεδ
  let Bad : Set (E × E) := {p | ε < dist p.1 p.2}
  have comparison (f g : E × E → E) (hf : Measurable f) (hg : Measurable g)
      (hd : ∀ p, dist (g p) (f p) = dist p.1 p.2) (A : Set E) (hA : MeasurableSet A) :
      (γ.map f) A ≤ (γ.map g) (Metric.thickening δ.toReal A) + δ := by
    rw [Measure.map_apply hf hA,Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
    calc
      _ ≤ γ ((g ⁻¹' Metric.thickening δ.toReal A) ∪ Bad) := by
        apply measure_mono
        intro x hx
        by_cases h : x ∈ Bad
        · exact Or.inr h
        · left
          apply Metric.mem_thickening_iff.mpr
          refine ⟨f x,hx,?_⟩
          rw [hd]
          exact (le_of_not_gt h).trans_lt hεδ'
      _ ≤ γ (g ⁻¹' Metric.thickening δ.toReal A) + γ Bad := measure_union_le _ _
      _ ≤ _ := add_le_add le_rfl (hbad.trans hεδ.le)
  rw [← hfst, ← hsnd]
  exact ⟨comparison Prod.fst Prod.snd measurable_fst measurable_snd
      (fun p => dist_comm p.2 p.1) A hA,
    comparison Prod.snd Prod.fst measurable_snd measurable_fst (fun _ => rfl) A hA⟩

end WP.V5.Brownian.Classical

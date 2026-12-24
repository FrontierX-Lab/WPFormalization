import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumLimit
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Papers.WP.Proof.Probability.CompactVaguePairingLocalization
import Papers.WP.Proof.Probability.CompactVaguePairingFiniteMeasure
import Papers.WP.Proof.Probability.PoissonNullWindows
import Papers.WP.Proof.Probability.PointMeasureAtoms
import Mathlib.Order.Interval.Set.Infinite

/-! Ordered points of the original quadratic dense spectral process. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Probability

open Set Filter MeasureTheory
open scoped ENNReal NNReal _root_.Topology

/-- The point of rank `k+1`, with multiplicity and with value infinity
when the configuration has fewer than `k+1` points. -/
def orderedPoint (ξ : PointMeasure ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | k < ξ.count ℝ≥0 (nnrealPrefixWindow t)})

private lemma compact_nnreal_Iic (t : ℝ≥0) : IsCompact (Iic t) := by
  simpa only [nnrealPrefixWindow, closure_Iic] using (nnrealPrefixWindow t).compactClosure

lemma orderedPoint_le_iff (ξ : PointMeasure ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    orderedPoint ξ k ≤ (t : ℝ≥0∞) ↔ k < ξ.count ℝ≥0 (nnrealPrefixWindow t) := by
  constructor
  · intro h
    by_contra! hsmall
    let μ := ξ.toMeasure
    have hfin (u : ℝ≥0) : μ (Iic u) ≠ ∞ := (compact_nnreal_Iic u).measure_lt_top.ne
    have hsingle (u : ℝ≥0) : μ (Iic u) = (ξ.count ℝ≥0 (nnrealPrefixWindow u) : ℝ≥0∞) :=
      ξ.count_spec ℝ≥0 (nnrealPrefixWindow u)
    have hlim : Tendsto (fun u : ℝ≥0 => μ (Iic u)) (𝓝[Ioi t] t) (𝓝 (μ (Iic t))) := by
      have he : ⋂ u > t, Iic u = Iic t := by
        ext x
        simp only [mem_iInter, mem_Iic]
        exact ⟨fun h => le_of_not_gt fun hxt =>
          let ⟨u, htu, hux⟩ := exists_between hxt
          hux.not_ge (h u htu), fun h u hu => h.trans hu.le⟩
      rw [← he]
      exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iic.nullMeasurableSet)
        (fun _ _ _ huv => Iic_subset_Iic.mpr huv) ⟨t+1, by simp, hfin _⟩
    have hlt : μ (Iic t) < ((k+1 : ℕ) : ℝ≥0∞) := by
      rw [hsingle]
      exact_mod_cast Nat.lt_succ_of_le hsmall
    have hne : NeBot (𝓝[Ioi t] t) := mem_closure_iff_nhdsWithin_neBot.mp
      (by simpa only [closure_Ioi t] using (show t ∈ Ici t by simp))
    obtain ⟨u, hu, hum⟩ := ((hlim.eventually_lt_const hlt).and self_mem_nhdsWithin).exists
    have hub : (u : ℝ≥0∞) ≤ orderedPoint ξ k := by
      apply le_sInf
      rintro _ ⟨v, hv, rfl⟩
      rw [ENNReal.coe_le_coe]
      by_contra! hvu
      have hmv : μ (Iic v) ≤ μ (Iic u) := measure_mono (Iic_subset_Iic.mpr hvu.le)
      have hv' : ((k+1 : ℕ) : ℝ≥0∞) ≤ μ (Iic v) := by
        rw [hsingle]
        exact_mod_cast hv
      exact hu.not_ge (hv'.trans hmv)
    exact (show t < u from hum).not_ge (ENNReal.coe_le_coe.mp (hub.trans h))
  · intro h
    exact sInf_le ⟨t, h, rfl⟩

/-- The prefix count is locally constant at configurations with no atom
at its right endpoint, in the original compact-test vague topology. -/
lemma continuousAt_pointMeasure_prefixCount (t : ℝ≥0) (ξ : PointMeasure ℝ≥0)
    (ha : ξ.toMeasure {t} = 0) :
    ContinuousAt (fun ζ : PointMeasure ℝ≥0 => ζ.count ℝ≥0 (nnrealPrefixWindow t)) ξ := by
  obtain ⟨χ, hχ, hone⟩ := exists_compactVagueCutoff (compact_nnreal_Iic t)
  let f : ℝ≥0 → ℝ := (Iic t).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator measurableSet_Iic
  have hbound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := ⟨1, fun x => by
    by_cases hx : x ∈ Iic t <;> simp [f, hx]⟩
  let m := compactVagueLocalization χ ξ
  have hat : (m : Measure ℝ≥0) {t} = 0 :=
    compactVagueLocalization_absolutelyContinuous χ ξ ha
  have hc : ∀ᵐ x ∂(m : Measure ℝ≥0), ContinuousAt f x := by
    filter_upwards [show ∀ᵐ x ∂(m : Measure ℝ≥0), x ∉ ({t} : Set ℝ≥0) from
      ae_iff.mpr (by simpa using hat)] with x hx
    have hxt : x ≠ t := hx
    rcases lt_or_gt_of_ne hxt with h | h
    · apply (continuousAt_const (y := (1 : ℝ))).congr
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [f, show y ≤ t from (show y < t from hy).le]
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [f, show ¬ y ≤ t from (show t < y from hy).not_ge]
  have hcont := (continuousAt_integral_bounded_of_ae_continuous m f hf hbound hc).comp
    (compactVagueLocalization_continuous χ hχ).continuousAt
  have he (ζ : PointMeasure ℝ≥0) :
      (∫ x, f x ∂(compactVagueLocalization χ ζ : Measure ℝ≥0)) =
        (ζ.count ℝ≥0 (nnrealPrefixWindow t) : ℝ) := by
    rw [compactVagueLocalization_integral_eq χ hχ f (hone.mono (by
      intro x hx
      by_contra hn
      exact hx (by simp [f, hn]))), show f = (Iic t).indicator (1 : ℝ≥0 → ℝ) from rfl,
      integral_indicator_one measurableSet_Iic]
    change (ζ.toMeasure (Iic t)).toReal = _
    rw [show ζ.toMeasure (Iic t) = _ from ζ.count_spec ℝ≥0 (nnrealPrefixWindow t)]
    simp
  simp only [Function.comp_def, he] at hcont
  change Tendsto _ _ _ at hcont
  have hnear := hcont.eventually (Metric.ball_mem_nhds _ (zero_lt_one : (0 : ℝ) < 1))
  rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
  filter_upwards [hnear] with ζ hζ
  let a := ζ.count ℝ≥0 (nnrealPrefixWindow t)
  let b := ξ.count ℝ≥0 (nnrealPrefixWindow t)
  have hd : |(a : ℝ)-(b : ℝ)| < 1 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hζ
  have hab : (a : ℝ) < ((b+1 : ℕ) : ℝ) := by push_cast; linarith [(abs_lt.mp hd).2]
  have hba : (b : ℝ) < ((a+1 : ℕ) : ℝ) := by push_cast; linarith [(abs_lt.mp hd).1]
  have ha' : a < b+1 := by exact_mod_cast hab
  have hb' : b < a+1 := by exact_mod_cast hba
  change a = b
  omega

private lemma exists_noAtom_between (ξ : PointMeasure ℝ≥0) {a b : ℝ≥0∞} (hab : a < b) :
    ∃ s : ℝ≥0, a < (s : ℝ≥0∞) ∧ (s : ℝ≥0∞) < b ∧ ξ.toMeasure {s} = 0 := by
  obtain ⟨u, hau, hub⟩ := exists_between hab
  have hu : u ≠ ⊤ := ne_top_of_lt hub
  have ha : a ≠ ⊤ := ne_top_of_lt hab
  have hau' : a.toNNReal < u.toNNReal := by
    simpa only [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ha, ENNReal.coe_toNNReal hu] using hau
  have hf : (Iic u.toNNReal ∩ ξ.toMeasure.support).Finite :=
    pointMeasure_finite_atoms_of_measure_lt_top ξ (compact_nnreal_Iic _).measure_lt_top
  have hs : ∃ s ∈ Ioo a.toNNReal u.toNNReal, ξ.toMeasure {s} = 0 := by
    by_contra! h
    exact (Set.Ioo_infinite hau') (hf.subset fun s hs =>
      ⟨hs.2.le, (pointMeasure_mem_support_iff ξ s).mpr (h s hs)⟩)
  obtain ⟨s, ⟨hsl, hsu⟩, hξ⟩ := hs
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ha] at hsl
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hu] at hsu
  exact ⟨s, hsl, hsu.trans hub, hξ⟩

/-- The extended order statistic is continuous for the genuine vague topology,
including at configurations with too few points. -/
theorem continuous_orderedPoint (k : ℕ) :
    Continuous (fun ξ : PointMeasure ℝ≥0 => orderedPoint ξ k) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  have hlocal (s : ℝ≥0) (hs : ξ.toMeasure {s} = 0) :
      ∀ᶠ ζ in 𝓝 ξ, ζ.count ℝ≥0 (nnrealPrefixWindow s) = ξ.count ℝ≥0 (nnrealPrefixWindow s) := by
    have h := continuousAt_pointMeasure_prefixCount s ξ hs
    rwa [ContinuousAt, nhds_discrete ℕ, tendsto_pure] at h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s, has, hsξ, hs⟩ := exists_noAtom_between ξ ha
    filter_upwards [hlocal s hs] with ζ hz
    apply has.trans
    rw [← not_le, orderedPoint_le_iff, hz, ← orderedPoint_le_iff]
    exact hsξ.not_ge
  · intro b hb
    obtain ⟨s, hξs, hsb, hs⟩ := exists_noAtom_between ξ hb
    filter_upwards [hlocal s hs] with ζ hz
    apply lt_of_le_of_lt _ hsb
    rw [orderedPoint_le_iff, hz, ← orderedPoint_le_iff]
    exact hξs.le

/-- The first `r` extended ordered points, with the lowest point in slot zero. -/
def orderedPoints (r : ℕ) (ξ : PointMeasure ℝ≥0) : Fin r → ℝ≥0∞ :=
  fun i => orderedPoint ξ i.val

theorem continuous_orderedPoints (r : ℕ) : Continuous (orderedPoints r) :=
  continuous_pi fun i => continuous_orderedPoint i.val

open ProbabilityTheory WP.RandomGeometry

/-- Every rank is finite almost surely when the Poisson prefix mass attains
all nonnegative finite values. -/
theorem poisson_ae_orderedPoint_finite_of_prefix_mass
    (ν : Measure ℝ≥0) [IsFiniteMeasureOnCompacts ν]
    (hPrefix : ∀ x : ℝ, 0 ≤ x → ∃ t : ℝ≥0, (ν (Iic t)).toReal = x)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 ν Q) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure ℝ≥0)), ∀ k, orderedPoint ξ k < ∞ := by
  apply ae_all_iff.mpr
  intro k
  let Bad := {ξ : PointMeasure ℝ≥0 | orderedPoint ξ k = ∞}
  have hbound (x : ℝ) (hx : 0 ≤ x) :
      (Q : Measure (PointMeasure ℝ≥0)) Bad ≤ ∑ j ∈ Finset.range (k+1),
        ENNReal.ofReal (Real.exp (-x) * x ^ j / (j.factorial : ℝ)) := by
    obtain ⟨t, ht⟩ := hPrefix x hx
    let B : Fin 1 → RelCompactBorelWindow ℝ≥0 := fun _ => nnrealPrefixWindow t
    let r := windowRates ℝ≥0 ν B
    have hd : DisjointWindows ℝ≥0 B := fun i j hij => (hij (Subsingleton.elim i j)).elim
    have hv := hQ 1 B hd
    have he : HasLaw (fun z : Fin 1 → ℕ => z 0) (poissonMeasure (r 0)) (productPoissonMeasure r) :=
      (measurePreserving_eval (fun i => poissonMeasure (r i)) (0 : Fin 1)).hasLaw
    have hl : HasLaw (fun ξ : PointMeasure ℝ≥0 => ξ.count ℝ≥0 (nnrealPrefixWindow t))
        (poissonMeasure (r 0)) Q := he.fun_comp hv
    have hr : (r 0 : ℝ) = x := ht
    calc
      _ ≤ (Q : Measure (PointMeasure ℝ≥0)) {ξ | ξ.count ℝ≥0 (nnrealPrefixWindow t) ≤ k} := by
        apply measure_mono
        intro ξ hξ
        change ξ.count ℝ≥0 (nnrealPrefixWindow t) ≤ k
        apply le_of_not_gt
        intro hcount
        have hinf : orderedPoint ξ k = ∞ := hξ
        have hle := (orderedPoint_le_iff ξ k t).mpr hcount
        rw [hinf, top_le_iff] at hle
        exact ENNReal.coe_ne_top hle
      _ = poissonMeasure (r 0) (Iic k) := hl.measure_eq measurableSet_Iic
      _ ≤ _ := by
        have hI : Iic k = ⋃ j ∈ Finset.range (k+1), ({j} : Set ℕ) := by
          ext j
          simp
        rw [hI]
        refine (measure_biUnion_finset_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro j _
        rw [poissonMeasure_singleton, hr]
  have ht : Tendsto (fun x : ℝ => ∑ j ∈ Finset.range (k+1),
      ENNReal.ofReal (Real.exp (-x) * x ^ j / (j.factorial : ℝ))) atTop (𝓝 0) := by
    have h (j : ℕ) : Tendsto (fun x : ℝ =>
        ENNReal.ofReal (Real.exp (-x) * x ^ j / (j.factorial : ℝ))) atTop (𝓝 0) := by
      have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial : ℝ)
      simpa only [mul_comm (Real.exp _), zero_div, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h'
    simpa using tendsto_finsetSum (Finset.range (k+1)) (fun j _ => h j)
  have hz : (Q : Measure (PointMeasure ℝ≥0)) Bad = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => hbound x hx)) zero_le
  exact ae_iff.mpr (by simpa only [not_lt, top_le_iff] using hz)

/-- The ordered points of the quadratic Poisson law are all finite almost surely. -/
theorem quadraticPoisson_ae_orderedPoint_finite
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure ℝ≥0)), ∀ k, orderedPoint ξ k < ∞ := by
  apply poisson_ae_orderedPoint_finite_of_prefix_mass quadraticLengthIntensity ?_ Q hQ
  intro x hx
  let t := NNReal.sqrt (Real.toNNReal x)
  refine ⟨t, ?_⟩
  rw [quadraticLengthIntensity_Iic]
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt,
    Real.coe_toNNReal x hx]

end WP.Probability

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry WP.V5.DenseCapCount
open WP.V5.DenseShifts WP.Spectral.RelativeGeodesic WP.V5.Stage1.PruningScoreLawTransfer
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (R : SpectralClassicalRegularity W hGraph)

/-- Every fixed initial list of actual positive eigenvalues, with multiplicity,
converges jointly whenever the corresponding source spectrum point law does. -/
theorem source_dense_ordered_spectrum_law_of_point_law (n : ℕ → ℕ) (r : ℕ)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (h : LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => orderedPoints r (sourceDenseSpectrumPoint W hGraph R g (n g) X))
      Q (orderedPoints r) := by
  exact lawConverges_continuous_map _ _ _ _ h _ (continuous_orderedPoints r)

/-- The identical consequence for the equivalent normalization by A_g. -/
theorem source_dense_ordered_spectrum_law_Ag_of_point_law (n : ℕ → ℕ) (hn : DenseGrowth n)
    (r : ℕ) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (h : LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => orderedPoints r (sourceDenseSpectrumPointAg W hGraph R g (n g) X))
      Q (orderedPoints r) := by
  exact lawConverges_continuous_map _ _ _ _
    (lawConverges_sourceDenseSpectrumPointAg_of_PS W hGraph R n hn Q h) _
    (continuous_orderedPoints r)

end WP.V5.Stage1.PruningCapScoreComparison

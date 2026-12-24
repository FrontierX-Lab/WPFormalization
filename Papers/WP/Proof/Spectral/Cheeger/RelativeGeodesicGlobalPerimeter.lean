import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNormalTube
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.Lindelof

/-! Finite compact refinement of the interface for the relative perimeter argument. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Function Set MeasureTheory
open scoped ENNReal NNReal Topology

/-- A measurable interface of finite measure may be approximated in length
by disjoint compact subsets, each carried by a single member of an open cover. -/
theorem exists_disjoint_compact_chart_refinement
    {X ι : Type*} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (lengthMeasure : Measure X) {S : Set X} (hS : MeasurableSet S)
    (hfin : lengthMeasure S ≠ ⊤)
    (O : ι → Set X) (hO : ∀ i, IsOpen (O i)) (hcover : S ⊆ ⋃ i, O i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (j : Fin n → ι) (K : Fin n → Set X),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ S ∩ O (j i)) ∧
        Pairwise (Disjoint on K) ∧
          lengthMeasure S < (∑ i, lengthMeasure (K i)) + ENNReal.ofReal ε := by
  classical
  let μ := lengthMeasure.restrict S
  have hμ : μ univ = lengthMeasure S := Measure.restrict_apply_univ S
  have : IsFiniteMeasure μ := ⟨by rwa [hμ, lt_top_iff_ne_top]⟩
  have hrestrict {T : Set X} (hT : MeasurableSet T) (hTS : T ⊆ S) :
      μ T = lengthMeasure T := by
    rw [show μ = lengthMeasure.restrict S from rfl, Measure.restrict_apply hT,
      inter_eq_left.mpr hTS]
  obtain ⟨K₀, hK₀S, hK₀, hK₀mass⟩ := hS.exists_isCompact_lt_add (μ := μ)
    (measure_lt_top μ S).ne (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨I, hI⟩ := hK₀.elim_finite_subcover O hO (hK₀S.trans hcover)
  let n := I.card
  let e : Fin n ≃ ↑I := (Fintype.equivFinOfCardEq (by simp [n])).symm
  let j : Fin n → ι := fun i => (e i).val
  let U : Fin n → Set X := fun i => K₀ ∩ O (j i)
  let V := disjointed U
  have hUmeas (i : Fin n) : MeasurableSet (U i) :=
    hK₀.measurableSet.inter (hO (j i)).measurableSet
  have hVmeas (i : Fin n) : MeasurableSet (V i) := by
    rw [show V i = U i ∩ ⋂ k < i, (U k)ᶜ from disjointed_eq_inter_compl U i]
    exact (hUmeas i).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => (hUmeas k).compl)
  have hVcover : (⋃ i, V i) = K₀ := by
    rw [show (⋃ i, V i) = ⋃ i, U i from iUnion_disjointed]
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hI hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨k, hk⟩, hx, ?_⟩
    simpa only [j, Equiv.apply_symm_apply] using hxk
  have hVmass : μ K₀ = ∑ i, μ (V i) := by
    rw [← hVcover, measure_iUnion (disjoint_disjointed U) hVmeas, tsum_fintype]
  let δ : ℝ := (ε / 2) / ((n : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsum : (∑ _i : Fin n, ENNReal.ofReal δ) ≤ ENNReal.ofReal (ε / 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul,
      nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    calc
      (n : ℝ) * δ ≤ ((n : ℝ) + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 2 := by
        rw [mul_comm, show δ = (ε / 2) / ((n : ℝ) + 1) from rfl,
          div_mul_cancel₀ _ (by positivity)]
  choose K hKV hKcompact hKmass using fun i =>
    (hVmeas i).exists_isCompact_lt_add (μ := μ) (measure_lt_top μ (V i)).ne
      (ENNReal.ofReal_pos.mpr hδ).ne'
  have hKU (i : Fin n) : K i ⊆ U i := (hKV i).trans (disjointed_subset U i)
  have hKS (i : Fin n) : K i ⊆ S ∩ O (j i) :=
    (hKU i).trans (inter_subset_inter_left _ hK₀S)
  refine ⟨n, j, K, hKcompact, hKS, fun i k hik =>
    (disjoint_disjointed U hik).mono (hKV i) (hKV k), ?_⟩
  rw [hrestrict hS Subset.rfl] at hK₀mass
  calc
    lengthMeasure S < μ K₀ + ENNReal.ofReal (ε / 2) := hK₀mass
    _ ≤ (∑ i, (μ (K i) + ENNReal.ofReal δ)) + ENNReal.ofReal (ε / 2) := by
      rw [hVmass]
      exact add_le_add (Finset.sum_le_sum fun i _ => (hKmass i).le) le_rfl
    _ ≤ (∑ i, lengthMeasure (K i)) + ENNReal.ofReal ε := by
      have hsum : (∑ i, μ (K i)) = ∑ i, lengthMeasure (K i) :=
        Finset.sum_congr rfl fun i _ =>
          hrestrict (hKcompact i).measurableSet ((hKS i).trans inter_subset_left)
      rw [Finset.sum_add_distrib, add_assoc, hsum]
      refine add_le_add le_rfl ((add_le_add hδsum le_rfl).trans ?_)
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- The neighborhoods of a finite disjoint family of compact sets can be
chosen pairwise disjoint. -/
theorem exists_pairwise_disjoint_chart_thickenings
    {X ι : Type*} [MetricSpace X] [Finite ι] (K : ι → Set X)
    (hK : ∀ i, IsCompact (K i)) (hdisj : Pairwise (Disjoint on K)) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧
      Pairwise (Disjoint on fun i => Metric.thickening (r i) (K i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let others (i : ι) := ⋃ j ∈ Finset.univ.erase i, K j
  have hclosed (i : ι) : IsClosed (others i) :=
    isClosed_biUnion_finset (fun j _ => (hK j).isClosed)
  have hin (i j : ι) (hij : i ≠ j) : K i ⊆ others j :=
    subset_biUnion_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  have hi (i : ι) : Disjoint (K i) (others i) := by
    refine Set.disjoint_left.mpr fun z hz hzo => ?_
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hzo
    exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hj).1.symm) hz hzj
  choose r hr hsep using fun i => (hi i).exists_thickenings (hK i) (hclosed i)
  refine ⟨r, hr, fun i j hij => ?_⟩
  have aux (i j : ι) (hij : i ≠ j) (hrij : r i ≤ r j) :
      Disjoint (Metric.thickening (r i) (K i)) (Metric.thickening (r j) (K j)) :=
    (hsep j).symm.mono_left ((Metric.thickening_mono hrij _).trans
      (Metric.thickening_subset_of_subset _ (hin i j hij)))
  exact (le_total (r i) (r j)).elim (aux i j hij) (fun h => (aux j i hij.symm h).symm)

open WP.Analysis.RelaxedCheeger

/-- A local test that charges the length of a compact section of the interface.
The area bound is localized to the given neighborhood, so different sections
may be charged in a single relaxed perimeter test. -/
structure CompactInterfaceTube
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (D K N : Set X) (q : ℝ≥0∞) where
  transverse : Measure ℝ
  finite : IsFiniteMeasure transverse
  chart : ℝ × ℝ → X
  measurable : Measurable chart
  left : ℝ
  right : ℝ
  left_neg : left < 0
  right_pos : 0 < right
  density : ℝ≥0∞
  area : density • ((volume.restrict (Ioc left right)).prod transverse).map chart ≤ μ.restrict N
  speed : ∀ᵐ t ∂transverse, LipschitzWith 1 (fun r => chart (r, t))
  outside : ∀ᵐ t ∂transverse, ∀ r ∈ Ioo left 0, chart (r, t) ∉ D
  inside : ∀ᵐ t ∂transverse, ∀ r ∈ Ioo 0 right, chart (r, t) ∈ D
  length : (Measure.hausdorffMeasure 1 : Measure X) K ≤ q * (density * transverse univ)

/-- Local tests for compact chart sections give one global length estimate.
The compact refinement loses arbitrarily little interface length. -/
theorem hausdorff_length_le_mul_perimeter_of_local_transverse_tubes
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    {D S : Set X} (hD : MeasurableSet D) (hDfin : μ D ≠ ⊤)
    (hS : MeasurableSet S) (hSfin : (Measure.hausdorffMeasure 1 : Measure X) S ≠ ⊤)
    {q : ℝ≥0∞}
    (hchart : ∀ x : S, ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
      ∀ K ⊆ S ∩ O, IsCompact K → ∀ δ > 0,
        Nonempty (CompactInterfaceTube μ D K (Metric.thickening δ K) q)) :
    (Measure.hausdorffMeasure 1 : Measure X) S ≤ q * perimeter μ D hD hDfin := by
  classical
  choose O hO hxO htube using hchart
  have hcover : S ⊆ ⋃ x, O x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨n, j, K, hK, hsub, hdisj, hlen⟩ :=
    exists_disjoint_compact_chart_refinement (Measure.hausdorffMeasure 1) hS hSfin O hO hcover
      (show (0 : ℝ) < ε from NNReal.coe_pos.mpr hε)
  obtain ⟨δ, hδ, hδdisj⟩ := exists_pairwise_disjoint_chart_thickenings K hK hdisj
  let N (i : Fin n) := Metric.thickening (δ i) (K i)
  let T (i : Fin n) : CompactInterfaceTube μ D (K i) (N i) q :=
    (htube (j i) (K i) (hsub i) (hK i) (δ i) (hδ i)).some
  have harea : (∑ i, (T i).density •
      ((volume.restrict (Ioc (T i).left (T i).right)).prod (T i).transverse).map (T i).chart) ≤
      μ := by
    calc
      _ ≤ ∑ i, μ.restrict (N i) := Finset.sum_le_sum fun i _ => (T i).area
      _ = μ.restrict (⋃ i, N i) := by
        rw [Measure.restrict_iUnion hδdisj
          (fun _ => Metric.isOpen_thickening.measurableSet), Measure.sum_fintype]
      _ ≤ μ := Measure.restrict_le_self
  have hcompare : (∑ i, (T i).density * (T i).transverse univ) ≤ perimeter μ D hD hDfin :=
    finite_normal_tubes_transverse_mass_le_perimeter μ Finset.univ hD hDfin
      (fun i => (T i).transverse) (fun i _ => (T i).finite)
      (fun i => (T i).chart) (fun i _ => (T i).measurable)
      (fun i => (T i).left) (fun _ => 0) (fun i => (T i).right)
      (fun i _ => (T i).left_neg) (fun i _ => (T i).right_pos) (fun i => (T i).density)
      harea (fun i _ => (T i).speed) (fun i _ => (T i).outside) (fun i _ => (T i).inside)
  have hKlength : (∑ i, (Measure.hausdorffMeasure 1 : Measure X) (K i)) ≤
      q * perimeter μ D hD hDfin := by
    calc
      _ ≤ ∑ i, q * ((T i).density * (T i).transverse univ) :=
        Finset.sum_le_sum fun i _ => (T i).length
      _ = _ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcompare zero_le
  simpa only [ENNReal.ofReal_coe_nnreal] using hlen.le.trans (add_le_add hKlength le_rfl)

/-- Arbitrarily sharp local comparisons give the unit-coefficient global
bound between interface length and relative perimeter. -/
theorem hausdorff_length_le_perimeter_of_local_transverse_tubes
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    {D S : Set X} (hD : MeasurableSet D) (hDfin : μ D ≠ ⊤)
    (hS : MeasurableSet S) (hSfin : (Measure.hausdorffMeasure 1 : Measure X) S ≠ ⊤)
    (hchart : ∀ q : ℝ, 1 < q → ∀ x : S,
      ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
        ∀ K ⊆ S ∩ O, IsCompact K → ∀ δ > 0,
          Nonempty (CompactInterfaceTube μ D K (Metric.thickening δ K) (ENNReal.ofReal q))) :
    (Measure.hausdorffMeasure 1 : Measure X) S ≤ perimeter μ D hD hDfin := by
  have hlim : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hprod := ENNReal.Tendsto.mul_const hlim
    (b := perimeter μ D hD hDfin) (Or.inl one_ne_zero)
  have hl : ∀ᶠ q : ℝ in 𝓝[>] (1 : ℝ), (Measure.hausdorffMeasure 1 : Measure X) S ≤
      ENNReal.ofReal q * perimeter μ D hD hDfin := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hausdorff_length_le_mul_perimeter_of_local_transverse_tubes μ hD hDfin hS hSfin
      (hchart q hq)
  simpa only [one_mul] using ge_of_tendsto hprod hl

/-- A countable exhaustion removes the total length finiteness condition
when locally the interface has finite length. -/
theorem hausdorff_length_le_perimeter_of_locally_finite_transverse_tubes
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    {D S : Set X} (hD : MeasurableSet D) (hDfin : μ D ≠ ⊤) (hS : MeasurableSet S)
    (hchart : ∀ q : ℝ, 1 < q → ∀ x : S,
      ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
        (Measure.hausdorffMeasure 1 : Measure X) (S ∩ O) ≠ ⊤ ∧
        ∀ K ⊆ S ∩ O, IsCompact K → ∀ δ > 0,
          Nonempty (CompactInterfaceTube μ D K (Metric.thickening δ K) (ENNReal.ofReal q))) :
    (Measure.hausdorffMeasure 1 : Measure X) S ≤ perimeter μ D hD hDfin := by
  classical
  let H : Measure X := Measure.hausdorffMeasure 1
  choose O hO hmem hfin _ using hchart 2 (by norm_num)
  have hcover : S ⊆ ⋃ x, O x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨J, hJ, hJcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover O hO hcover
  have : Countable J := hJ
  let T (F : Finset J) := ⋃ j ∈ F, S ∩ O j
  have hTsub (F : Finset J) : T F ⊆ S := iUnion₂_subset fun _ _ => inter_subset_left
  have hST : S = ⋃ F, T F := by
    apply Subset.antisymm _ (iUnion_subset hTsub)
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hJcover hx)
    exact mem_iUnion.mpr ⟨{⟨j, hj⟩}, mem_iUnion₂.mpr ⟨⟨j, hj⟩, by simp, hx, hxj⟩⟩
  have hmono : Monotone T := fun F F' hFF' => by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨j, hFF' hj, hxj⟩
  change H S ≤ _
  rw [hST, hmono.directed_le.measure_iUnion]
  refine iSup_le fun F => hausdorff_length_le_perimeter_of_local_transverse_tubes μ hD hDfin
    (F.measurableSet_biUnion fun j _ => hS.inter (hO j).measurableSet)
    (measure_biUnion_ne_top F.finite_toSet fun j _ => hfin j) ?_
  intro q hq x
  obtain ⟨U, hU, hxu, _, htube⟩ := hchart q hq ⟨x, hTsub F x.property⟩
  exact ⟨U, hU, hxu, fun K hK hC δ hδ =>
    htube K (hK.trans (inter_subset_inter_left U (hTsub F))) hC δ hδ⟩

end WP.Spectral.RelativeGeodesic

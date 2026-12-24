import Papers.WP.Proof.Geometry.MeasuredGHPPolish.AmbientComparison
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.FiniteProkhorovLimit

/-! Geometry and finite measures have compatible limits in the shared
compact ambient obtained from a Hausdorff-Cauchy family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

/-- The ranges of a Hausdorff-Cauchy sequence of nonempty compact sets
are contained in one compact subset of the complete ambient. -/
theorem exists_compact_carrier_of_hausdorff_cauchy {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (S : ℕ → NonemptyCompacts Z) (hS : CauchySeq S) :
    ∃ K : Set Z, IsCompact K ∧ ∀ n, (S n : Set Z) ⊆ K := by
  let U := ⋃ n, (S n : Set Z)
  refine ⟨closure U, ?_, fun n => (subset_iUnion (fun j => (S j : Set Z)) n).trans subset_closure⟩
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨?_, isClosed_closure.isComplete⟩
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hS (ε / 2) (half_pos hε)
  let A := ⋃ j : Fin (N + 1), (S j.val : Set Z)
  have hA : IsCompact A := isCompact_iUnion fun j => (S j.val).isCompact
  obtain ⟨F, hF, hCover⟩ := (Metric.totallyBounded_iff.mp hA.totallyBounded) (ε / 2) (half_pos hε)
  refine ⟨F, hF, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  have hNear : ∃ y ∈ A, dist x y < ε / 2 := by
    by_cases hnN : n ≤ N
    · exact ⟨x, mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hnN⟩, hn⟩, by simpa using half_pos hε⟩
    · have hDist : hausdorffDist (S n : Set Z) (S N : Set Z) < ε / 2 :=
        hN n (by omega) N le_rfl
      have hFinite := hausdorffEDist_ne_top_of_nonempty_of_bounded (S n).nonempty (S N).nonempty
        (S n).isCompact.isBounded (S N).isCompact.isBounded
      obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hn hDist hFinite
      exact ⟨y, mem_iUnion.mpr ⟨⟨N, Nat.lt_succ_self N⟩, hy⟩, hxy⟩
  obtain ⟨y, hy, hxy⟩ := hNear
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hCover hy)
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  change dist y z < ε / 2 at hyz
  exact mem_ball.mpr ((dist_triangle x y z).trans_lt (by linarith))

/-- A limit of marked points belongs to the limiting compact set. -/
theorem root_mem_of_hausdorff_tendsto {Z : Type*} [MetricSpace Z]
    (S : ℕ → NonemptyCompacts Z) (L : NonemptyCompacts Z) (p : ℕ → Z) (q : Z)
    (hS : Tendsto S atTop (𝓝 L)) (hp : Tendsto p atTop (𝓝 q))
    (hMem : ∀ n, p n ∈ S n) : q ∈ L := by
  apply (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr
  apply le_antisymm _ infDist_nonneg
  apply le_of_tendsto_of_tendsto' (((continuous_infDist_pt (L : Set Z)).tendsto q).comp hp)
    (tendsto_iff_dist_tendsto_zero.mp hS)
  intro n
  have hFinite := hausdorffEDist_ne_top_of_nonempty_of_bounded (S n).nonempty L.nonempty
    (S n).isCompact.isBounded L.isCompact.isBounded
  exact infDist_le_hausdorffDist_of_mem (hMem n) hFinite

/-- Measures supported on moving compact sets have their Prokhorov limit
supported on the Hausdorff limit of those sets. -/
theorem finite_measure_supported_of_hausdorff_and_prokhorov
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (S : ℕ → NonemptyCompacts Z) (L : NonemptyCompacts Z)
    (u : ℕ → FiniteMeasure Z) (μ : FiniteMeasure Z)
    (hS : Tendsto S atTop (𝓝 L))
    (hU : Tendsto (fun n => levyProkhorovDist (u n : Measure Z) μ) atTop (𝓝 0))
    (hSupp : ∀ n, (u n : Measure Z) ((S n : Set Z)ᶜ) = 0) :
    (μ : Measure Z) ((L : Set Z)ᶜ) = 0 := by
  have hZero (r : ℝ) (hr : 0 < r) : (μ : Measure Z) (thickening r (L : Set Z))ᶜ = 0 := by
    apply le_antisymm _ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro b hb hbTop
    let d := min (r / 4) (b : ℝ) / 2
    have hd : 0 < d := half_pos (lt_min (by positivity) (by exact_mod_cast hb))
    have hdR : d < r / 2 := by
      dsimp only [d]
      linarith [min_le_left (r / 4) (b : ℝ)]
    have hdB : d ≤ (b : ℝ) := by
      dsimp only [d]
      linarith [min_le_right (r / 4) (b : ℝ), show 0 ≤ (b : ℝ) by positivity]
    have hS' := (tendsto_iff_dist_tendsto_zero.mp hS).eventually (Iio_mem_nhds (half_pos hr))
    have hU' := hU.eventually (Iio_mem_nhds hd)
    obtain ⟨n, hnS, hnU⟩ := (hS'.and hU').exists
    have hLev : levyProkhorovEDist (u n : Measure Z) μ < ENNReal.ofReal d :=
      (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _) ENNReal.ofReal_ne_top).mp
        (by simpa only [levyProkhorovDist, ENNReal.toReal_ofReal hd.le] using hnU)
    let A := thickening r (L : Set Z)
    have hA : MeasurableSet A := isOpen_thickening.measurableSet
    have hNear := right_measure_le_of_levyProkhorovEDist_lt hLev hA.compl
    rw [ENNReal.toReal_ofReal hd.le] at hNear
    have hDisj : thickening d Aᶜ ⊆ (S n : Set Z)ᶜ := by
      intro z hz hzn
      have hFinite := hausdorffEDist_ne_top_of_nonempty_of_bounded (S n).nonempty L.nonempty
        (S n).isCompact.isBounded L.isCompact.isBounded
      have hD : hausdorffDist (S n : Set Z) (L : Set Z) < r / 2 := hnS
      obtain ⟨w, hw, hzw⟩ := exists_dist_lt_of_hausdorffDist_lt hzn hD hFinite
      obtain ⟨v, hv, hzv⟩ := mem_thickening_iff.mp hz
      apply hv
      refine mem_thickening_iff.mpr ⟨w, hw, ?_⟩
      have hh := dist_triangle v z w
      rw [dist_comm v z] at hh
      linarith
    have hz := le_trans (measure_mono (μ := (u n : Measure Z)) hDisj) (le_of_eq (hSupp n))
    calc
      _ ≤ (u n : Measure Z) (thickening d Aᶜ) + ENNReal.ofReal d := hNear
      _ ≤ 0 + ↑b := add_le_add hz (by simpa using ENNReal.ofReal_le_ofReal hdB)
  have hCover : (L : Set Z)ᶜ = ⋃ k : ℕ, (thickening (1 / (k + 1 : ℝ)) (L : Set Z))ᶜ := by
    ext z
    constructor
    · intro hz
      have hr : 0 < infDist z (L : Set Z) := lt_of_le_of_ne infDist_nonneg
        (fun he => hz ((L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr he.symm))
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [mem_compl_iff, mem_thickening_iff_infDist_lt L.nonempty]
      exact not_lt_of_ge hk.le
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact fun h => hk (self_subset_thickening (by positivity) _ h)
  rw [hCover]
  exact measure_iUnion_null fun k => hZero _ (by positivity)

end WP.V5.MeasuredGeometry.PolishConstruction

import Papers.WP.Proof.Probability.MarkedFirstPointDefinitions
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Compactness.LocallyCompact

/-! Actual atoms forced by the integer-on-relatively-compact-sets definition
of point measures. No atomic representation is assumed. -/
noncomputable section
namespace WP.Probability

open MeasureTheory Set Filter
open scoped _root_.Topology ENNReal

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [LocallyCompactSpace E]

omit [LocallyCompactSpace E] in
theorem pointMeasure_singleton_nat (ξ : PointMeasure E) (x : E) :
    ∃ n : ℕ, ξ.toMeasure {x} = n :=
  ξ.integerOnRelCompact {x} (measurableSet_singleton x)
    (by rw [isClosed_singleton.closure_eq]; exact isCompact_singleton)

omit [LocallyCompactSpace E] in
theorem pointMeasure_one_le_singleton (ξ : PointMeasure E) {x : E}
    (hx : ξ.toMeasure {x} ≠ 0) : 1 ≤ ξ.toMeasure {x} := by
  obtain ⟨n, hn⟩ := pointMeasure_singleton_nat ξ x
  have hn0 : n ≠ 0 := by intro he; simp only [he, Nat.cast_zero] at hn; exact hx hn
  rw [hn]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- The topological support consists exactly of genuine positive atoms. -/
theorem pointMeasure_mem_support_iff (ξ : PointMeasure E) (x : E) :
    x ∈ ξ.toMeasure.support ↔ ξ.toMeasure {x} ≠ 0 := by
  constructor
  · intro hx hz
    obtain ⟨U, hxU, hU, hμU⟩ := Set.exists_isOpen_lt_of_lt (μ := ξ.toMeasure)
      {x} 1 (by rw [hz]; exact zero_lt_one)
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU (hxU (mem_singleton x))
    obtain ⟨n, hn⟩ := ξ.integerOnRelCompact K hK.measurableSet
      (by rwa [hK.isClosed.closure_eq])
    have hn1 : (n : ℝ≥0∞) < 1 := hn ▸ (measure_mono hKU).trans_lt hμU
    have hn0 : n = 0 := by exact_mod_cast (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hn1)))
    have hpos := (Measure.mem_support_iff_forall _).mp hx K (mem_interior_iff_mem_nhds.mp hxK)
    rw [hn, hn0, Nat.cast_zero] at hpos
    exact (lt_irrefl 0 hpos)
  · intro hx
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    exact (pos_iff_ne_zero.mpr hx).trans_le
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- A finite-mass set contains only finitely many atoms of an actual point measure. -/
theorem pointMeasure_finite_atoms_of_measure_lt_top (ξ : PointMeasure E)
    {B : Set E} (hB : ξ.toMeasure B < ∞) : (B ∩ ξ.toMeasure.support).Finite := by
  by_contra h
  have htop : ξ.toMeasure (B ∩ ξ.toMeasure.support) = ∞ :=
    (Set.not_finite.mp h).meas_eq_top ⟨1, one_ne_zero, fun x hx =>
      pointMeasure_one_le_singleton ξ ((pointMeasure_mem_support_iff ξ x).mp hx.2)⟩
  exact hB.not_ge (htop ▸ measure_mono inter_subset_left)

variable [SecondCountableTopology E]

/-- Every positive-mass measurable or nonmeasurable set contains an actual atom. -/
theorem pointMeasure_exists_atom_of_measure_ne_zero (ξ : PointMeasure E)
    {B : Set E} (hB : ξ.toMeasure B ≠ 0) : ∃ x ∈ B, ξ.toMeasure {x} ≠ 0 := by
  obtain ⟨x, hxB, hx⟩ := ξ.toMeasure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hB)
  exact ⟨x, hxB, (pointMeasure_mem_support_iff ξ x).mp hx⟩

/-- Whole-mark prefix finiteness suffices for an actual first atom whenever the
marked point measure is nonzero. The conclusion allows ties. -/
theorem exists_firstMarkedPoint_of_prefixFinite (ξ : PointMeasure MarkedLengthSpace)
    (hprefix : MarkedTimePrefixFinite ξ) (hne : ξ.toMeasure ≠ 0) :
    ∃ p : MarkedLengthSpace, IsFirstMarkedPoint ξ (markedFirstEmbed p) := by
  obtain ⟨q, _, hq⟩ := pointMeasure_exists_atom_of_measure_ne_zero ξ
    (show ξ.toMeasure univ ≠ 0 from (Measure.measure_univ_pos.mpr hne).ne')
  let B : Set MarkedLengthSpace := Iic q.1 ×ˢ (univ : Set ℕ)
  have hfinite : (B ∩ ξ.toMeasure.support).Finite :=
    pointMeasure_finite_atoms_of_measure_lt_top ξ (hprefix q.1)
  have hnonempty : (B ∩ ξ.toMeasure.support).Nonempty := by
    refine ⟨q, ?_, (pointMeasure_mem_support_iff ξ q).mpr hq⟩
    simp [B]
  obtain ⟨p, hp, hpmin⟩ := Set.exists_min_image (B ∩ ξ.toMeasure.support) Prod.fst hfinite hnonempty
  refine ⟨p, (isFirstMarkedPoint_embed ξ p).mpr ⟨(pointMeasure_mem_support_iff ξ p).mp hp.2, ?_⟩⟩
  by_contra hn
  obtain ⟨r, hr, hrAtom⟩ := pointMeasure_exists_atom_of_measure_ne_zero ξ hn
  have hrlt : r.1 < p.1 := hr.1
  have hple : p.1 ≤ q.1 := hp.1.1
  have hrB : r ∈ B := ⟨show r.1 ≤ q.1 from hrlt.le.trans hple, mem_univ _⟩
  have hrS := (pointMeasure_mem_support_iff ξ r).mpr hrAtom
  exact (not_lt_of_ge (hpmin r ⟨hrB, hrS⟩)) hrlt

end WP.Probability

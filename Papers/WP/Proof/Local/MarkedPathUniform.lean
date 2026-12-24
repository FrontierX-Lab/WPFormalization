import Papers.WP.Proof.Local.MarkedPathCompact

/-! Extend a modulus in probability from an eventual bound to the full sequence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

def eventualModulus (P : ℕ → ProbabilityMeasure C(I, ℝ)) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
    (P n).toMeasure (oscillates r ε) ≤ ENNReal.ofReal δ

theorem oscillates_mono {r s : ℝ} (hr : r ≤ s) (ε : ℝ) :
    oscillates r ε ⊆ oscillates s ε := by
  rintro f ⟨x,y,hxy,h⟩
  exact ⟨x,y,hxy.trans hr,h⟩

theorem single_path_modulus (Q : ProbabilityMeasure C(I, ℝ)) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ Q.toMeasure (oscillates r ε) ≤ ENNReal.ofReal δ := by
  obtain ⟨r,hr,h⟩ := weak_contour_uniform_modulus (fun _ => Q) Q tendsto_const_nhds ε δ hε hδ
  obtain ⟨_,he⟩ := h.exists
  refine ⟨r,hr,?_⟩
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le]
  refine (measureReal_mono ?_).trans he.le
  rintro f ⟨x,y,hxy,hh⟩
  exact ⟨x,y,hxy,hh.le⟩

theorem eventualModulus.uniform {P : ℕ → ProbabilityMeasure C(I, ℝ)}
    (h : eventualModulus P) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, (P n).toMeasure (oscillates r ε) ≤ ENNReal.ofReal δ := by
  obtain ⟨s,hs,he⟩ := h ε δ hε hδ
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have hu (k : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ n < k,
      (P n).toMeasure (oscillates r ε) ≤ ENNReal.ofReal δ := by
    induction k with
    | zero => exact ⟨s,hs,fun _ hn => by omega⟩
    | succ k ih =>
      obtain ⟨r,hr,hh⟩ := ih
      obtain ⟨a,ha,hw⟩ := single_path_modulus (P k) hε hδ
      refine ⟨min r a,lt_min hr ha,?_⟩
      intro n hn
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hl|rfl
      · exact (measure_mono (oscillates_mono (min_le_left _ _) _)).trans (hh n hl)
      exact (measure_mono (oscillates_mono (min_le_right _ _) _)).trans hw
  obtain ⟨r,hr,hh⟩ := hu N
  refine ⟨min r s,lt_min hr hs,fun n => ?_⟩
  rcases lt_or_ge n N with hl|hl
  · exact (measure_mono (oscillates_mono (min_le_left _ _) _)).trans (hh n hl)
  exact (measure_mono (oscillates_mono (min_le_right _ _) _)).trans (hN n hl)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

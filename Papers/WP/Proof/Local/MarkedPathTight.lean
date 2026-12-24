import Papers.WP.Proof.Local.MarkedPathUniform

/-! A modulus in probability and tight initial values give tight path laws. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem eventualModulus.tight {P : ℕ → ProbabilityMeasure C(I, ℝ)} (h : eventualModulus P)
    (h₀ : IsTightMeasureSet (range fun n => ((P n).map (fun f => f 0) : Measure ℝ))) :
    IsTightMeasureSet (range fun n => (P n : Measure C(I, ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h₀ ⊢
  intro ε hε
  have hp := ENNReal.half_pos hε.ne'
  obtain ⟨K,hK,hμ⟩ := h₀ _ hp
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable hp.ne' ℕ
  have hu (k : ℕ) := h.uniform (show 0 < 1 / ((k : ℝ) + 1) by positivity)
    (show 0 < (δ k : ℝ) by exact_mod_cast hδ k)
  choose r hr he using hu
  refine ⟨_,pathSet_compact hr B,?_⟩
  rintro _ ⟨n,rfl⟩
  let μ := (P n).toMeasure
  have ht : μ ((fun f => f 0) ⁻¹' Kᶜ) ≤ ε / 2 := by
    have hh := hμ _ (mem_range_self n)
    simpa only [ProbabilityMeasure.toMeasure_map,Measure.map_apply
      (continuous_eval_const (0 : I)).measurable hK.measurableSet.compl] using hh
  let E (k : ℕ) := oscillates (r k) (1 / ((k : ℝ) + 1))
  have hh : μ (⋃ k, E k) ≤ ε / 2 := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum ?_).trans hs.le)
    intro k
    simpa only [ENNReal.ofReal_coe_nnreal] using he k n
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ht hh).trans (ENNReal.add_halves _).le))
  intro f hf
  by_cases hk : f 0 ∈ K
  · refine Or.inr ?_
    by_contra ha
    apply hf
    refine subset_closure ⟨?_,fun k hx => ha (mem_iUnion.mpr ⟨k,hx⟩)⟩
    simpa only [id_eq,Real.norm_eq_abs] using hB _ hk
  exact Or.inl hk

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

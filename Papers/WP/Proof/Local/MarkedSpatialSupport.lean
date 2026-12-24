import Papers.WP.Proof.Local.MarkedSpatialMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryUniformHeightErrors

/-! The depth and atom restrictions are satisfied on sets of probability
arbitrarily close to one at the fixed physical leaf count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem positive_word :
    ∀ᵐ w ∂originalOrdinaryMarkedWordLaw, originalOrdinaryMarkedWordLaw {w} ≠ 0 := by
  have h : ∀ᵐ w ∂originalOrdinaryMarkedWordLaw, ∀ v : Word,
      originalOrdinaryMarkedWordLaw {v} = 0 → w ≠ v := by
    apply ae_all_iff.mpr
    intro v
    by_cases hv : originalOrdinaryMarkedWordLaw {v} = 0
    · have hn : ∀ᵐ w ∂originalOrdinaryMarkedWordLaw, w ∉ ({v} : Set Word) :=
        ae_iff.mpr (by simpa)
      filter_upwards [hn] with w hw
      exact fun _ => hw
    · exact Eventually.of_forall fun _ he => (hv he).elim
  filter_upwards [h] with w hw
  exact fun h0 => hw w h0 rfl

theorem ae_actual_shape (N : ℕ) :
    ∀ᵐ t ∂ChildLaw.conditionedChild N,
      (∃ u : OrdinaryExplorationTree, u.val.val = t) ∧
      ∃ s : MarkedSpatialShape, s.code = ordinaryMarkedWordReadout t ∧
        originalOrdinaryMarkedWordLaw {s.code} ≠ 0 := by
  unfold ChildLaw.conditionedChild
  apply Measure.ae_smul_measure
  apply ae_restrict_of_ae
  have hh : ∀ᵐ w ∂originalOrdinaryMarkedWordLaw, ∃ s : MarkedSpatialShape,
      s.code = w ∧ originalOrdinaryMarkedWordLaw {s.code} ≠ 0 := by
    filter_upwards [positive_word,originalOrdinaryMarkedWordLaw_ae_reads] with w hw hr
    obtain ⟨s,hs⟩ := decode w hr
    exact ⟨s,hs,by rwa [hs]⟩
  have hw := (ae_map_iff measurable_ordinaryMarkedWordReadout.aemeasurable
    (Set.to_countable _).measurableSet).mp hh
  filter_upwards [hw,SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
    criticalOrdinaryHalf_ae_noRightCubicAngles] with t ht hs hr
  exact ⟨⟨⟨⟨t,hs⟩,hr⟩,rfl⟩,ht⟩

def usable (N : ℕ) (K : ℝ) (D : ℕ) : Set Word :=
  {w | ∃ s : MarkedSpatialShape, s.code = w ∧
    originalOrdinaryMarkedWordLaw {s.code} ≠ 0 ∧ s.code ∉ exceptional K N D ∧
    ∀ p ∈ s.cylinder.rankPaths, p.length ≤ D}

def rankCeiling (K : ℝ) (N : ℕ) := ⌊K * Real.sqrt (N : ℝ)⌋₊

theorem rankCeiling_le {K : ℝ} (hK : 0 ≤ K) (N : ℕ) :
    (rankCeiling K N : ℝ) ≤ K * Real.sqrt N :=
  Nat.floor_le (by positivity)

theorem usable_prob (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
      (ChildLaw.conditionedChild N).real
        (ordinaryMarkedWordReadout ⁻¹' usable N K (rankCeiling K N))ᶜ ≤ δ := by
  let p : ProbabilityMeasure C(Icc (0 : ℝ) 1, ℝ) := ⟨Measure.dirac 0,inferInstance⟩
  obtain ⟨K,hK,hd⟩ := originalHalfType_fixedLeaf_ordinaryDepth_tight p (δ / 2) (half_pos hδ)
  have hx := exceptional_vanishes K hK.le (rankCeiling K)
    (Eventually.of_forall (rankCeiling_le hK.le))
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop 0,hd,hx.eventually (gt_mem_nhds (half_pos hδ))]
    with N hn hD hE
  let := ChildLaw.conditionedChild_probability N hn
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans ((add_le_add hD hE.le).trans (by linarith)))
  filter_upwards [ae_actual_shape N] with t ht
  obtain ⟨⟨u,hu⟩,s,hs,hpos⟩ := ht
  intro hbad
  by_cases h : ordinaryMarkedWordReadout t ∈ exceptional K N (rankCeiling K N)
  · exact Or.inr h
  left
  by_contra h0
  refine hbad ⟨s,hs,hpos,by rwa [hs],?_⟩
  intro v hv
  have hlen := List.mem_map_of_mem (f := List.length) hv
  rw [s.actual_rank_depths u (by rw [hu,hs]),← actualOrdinaryRightSiblingPaths_map_length] at hlen
  obtain ⟨q,hq,hqv⟩ := List.mem_map.mp hlen
  rw [← hqv]
  exact Nat.le_floor (le_of_not_gt fun hgt => h0 ⟨u,hu,q,hq,hgt.le⟩)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

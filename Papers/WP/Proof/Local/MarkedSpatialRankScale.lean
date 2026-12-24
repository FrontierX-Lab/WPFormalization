import Papers.WP.Proof.Local.MarkedSpatialReadout

/-! Uniform covariance comparison in the true fixed-leaf law, without
any depth cutoff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def scaledMinimum (N : ℕ) (t : FiniteTree) (i k : ℕ) : ℝ :=
  gridMinimum t i k / (actualOrdinaryRightSiblingMean * Real.sqrt N)

def scaledOverlap (N : ℕ) (t : FiniteTree) (i k : ℕ) : ℝ :=
  overlap (ordinaryMarkedWordReadout t) i k / Real.sqrt N

def discrepancy (N : ℕ) (ε : ℝ) : Set FiniteTree :=
  {t | ∃ i < (ordinaryMarkedWordReadout t).length,
        ∃ k < (ordinaryMarkedWordReadout t).length,
          ε ≤ |scaledMinimum N t i k - scaledOverlap N t i k|}

theorem discrepancy_vanishes (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => (ChildLaw.conditionedChild N).real (discrepancy N ε))
      atTop (𝓝 0) := by
  let p : ProbabilityMeasure C(I, ℝ) := ⟨Measure.dirac 0,inferInstance⟩
  let M := actualOrdinaryRightSiblingMean
  have hm : 0 < M := actualOrdinaryRightSiblingMean_pos
  let a := ε * M / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have ht := originalHalfType_fixedLeaf_uniform_rightSibling_error_vanishes p a ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun N => ENNReal.toReal_nonneg) ?_
  have hh : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hh.eventually_gt_atTop (M / a)] with N hn hN
  let := ChildLaw.conditionedChild_probability N hn
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_actual_shape N] with t hshape
  obtain ⟨⟨u,rfl⟩,s,hs,_⟩ := hshape
  rintro ⟨i,hi,k,hk,he⟩
  by_contra hbad
  have hc : siblingControl u (a * Real.sqrt N) := by
    intro q hq
    exact le_of_not_gt fun h => hbad ⟨u,rfl,q,hq,h.le⟩
  have hg := grid_overlap u s hs i k hi hk _ hc
  let g := gridMinimum u.val.val i k
  let o : ℝ := overlap (ordinaryMarkedWordReadout u.val.val) i k
  have hn' : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have eq : scaledMinimum N u.val.val i k - scaledOverlap N u.val.val i k =
      (g - M * o) / (M * Real.sqrt N) := by
    change g / (M * Real.sqrt N) - o / Real.sqrt N = _
    field_simp
  rw [eq,abs_div,abs_of_pos (mul_pos hm hn'),le_div_iff₀ (mul_pos hm hn')] at he
  change |g - M * o| ≤ a * Real.sqrt N + M at hg
  have hl := (div_lt_iff₀ ha).mp hN
  have ha' : ε * (M * Real.sqrt N) = 2 * (a * Real.sqrt N) := by unfold a; ring
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

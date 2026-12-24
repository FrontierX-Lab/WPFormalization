import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueLowerTail

/-! The count-existence clause of §16.1 from the original moving tail law.
The fixed threshold is sent to zero only after taking the WP limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.V5.Spectral.HeckeScalarProof
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open scoped ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The same actual positive spectrum below the quarter has at least `j`
eigenvalues with WP probability tending to one, counting multiplicity. -/
theorem wp_actual_moving_at_least_count_below_quarter
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (h : LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id ∧
      ∀ a : ℝ, 0<a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
        ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))))
    (j : ℕ) :
    Tendsto (fun g=>wpProbability G g (n g)
      {X | (j : ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4) X}) atTop (𝓝 1) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _=>0)) :=
    {X | sourcePositiveCount W hG Q g (n g) (1/4) X < (j : ℝ≥0∞)}
  have hBadMeas (g : ℕ) : MeasurableSet (Bad g) :=
    measurableSet_lt (sourcePositiveCount_measurable W hG Q g (n g) _) measurable_const
  have hC : 0<edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  have hPoi' := ENNReal.tendsto_ofReal (finite_poisson_lower_tail_tendsto_zero j)
  rw [ENNReal.ofReal_zero] at hPoi'
  have hNo : Tendsto (fun g => μ g (Bad g)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx => (not_lt_of_ge bot_le hx).elim,fun ε hε => ?_⟩
    obtain ⟨x,hx,hsmall⟩ : ∃ x : ℝ,0<x ∧
        ENNReal.ofReal (Real.exp (-x)*∑ k ∈ Finset.range j,x^k/(k.factorial:ℝ)) < ε :=
      ((hPoi'.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop (0:ℝ))).exists.imp
        (fun x hx => ⟨hx.2,hx.1⟩)
    let a := edgeIntensityConstant/x
    have ha : 0<a := div_pos hC hx
    have hRate : edgeIntensityConstant/a=x := div_div_cancel₀ hC.ne'
    have hTail := wp_actual_moving_edge_lower_tail_probability hG Q n hPos j a ha
      (wp_actual_moving_edge_joint_closed_tail_counts hG Q n h 1 (fun _=>a) (fun _=>ha))
    rw [hRate] at hTail
    filter_upwards [hTail.eventually (gt_mem_nhds hsmall),hPos,eventually_ge_atTop (2:ℕ)] with g hg hp hGenus
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    let t := 1/4-a*(cuspScale g (n g))^2
    have ht : t<1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hp))
    apply (measure_mono ?_).trans_lt hg
    intro X hX
    change sourcePositiveCount W hG Q g (n g) (1/4) X < (j : ℝ≥0∞) at hX
    change movingSourcePrefixCount hG Q g (n g) a X < j
    rw [movingSourcePrefixCount,dite_eq_left ht,← Nat.cast_lt (α := ℝ≥0∞),
      sourcePositiveCountNat_cast W hG Q g (n g) t ht X]
    apply lt_of_le_of_lt _ hX
    rw [sourcePositiveCount_of_stable W hG Q g (n g) hs t,
      sourcePositiveCount_of_stable W hG Q g (n g) hs (1/4)]
    exact measure_mono (fun _ hy => le_trans hy ht.le)
  have hComp := ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0:ℝ≥0∞)).comp hNo
  simp only [tsub_zero] at hComp
  apply hComp.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let : IsProbabilityMeasure (μ g) :=
    wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hEq : {X | (j : ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4) X} = (Bad g)ᶜ := by
    ext X
    change (j : ℝ≥0∞) ≤ _ ↔ ¬ (_ < (j : ℝ≥0∞))
    exact not_lt.symm
  change 1 - μ g (Bad g) = μ g {X | (j : ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4) X}
  rw [hEq,measure_compl (hBadMeas g) (measure_ne_top (μ g) (Bad g)),measure_univ]

end WP.V5.Stage1.LiteralCutTransplant

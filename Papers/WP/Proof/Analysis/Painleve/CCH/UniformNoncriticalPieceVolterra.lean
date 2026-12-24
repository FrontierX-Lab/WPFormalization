import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A genuine Picard map on the complete space C([0,1],Complex^2),
restricted to its closed sup-norm ball. All integral/ODE conclusions are outputs. -/
noncomputable section
namespace WP.Analysis.PainlevePositivePrefix
open Set Metric MeasureTheory
open scoped Topology NNReal

abbrev PrefixTime := Icc (0 : ℝ) 1
abbrev PrefixState := Fin 2 → ℂ
abbrev PrefixSpace := BoundedContinuousFunction PrefixTime PrefixState
abbrev PrefixStateBall (R : ℝ) := closedBall (0 : PrefixState) R

def prefixProjection (t : ℝ) : PrefixTime := projIcc 0 1 zero_le_one t

lemma prefixProjection_continuous : Continuous prefixProjection :=
  continuous_projIcc (h := zero_le_one)

def prefixStateLift {R : ℝ} (f : PrefixSpace) (hf : ‖f‖ ≤ R) (t : PrefixTime) :
    PrefixStateBall R := ⟨f t, by
  apply mem_closedBall.mpr
  rw [dist_zero_right]
  exact (f.norm_coe_le_norm t).trans hf⟩

lemma prefixStateLift_continuous {R : ℝ} (f : PrefixSpace) (hf : ‖f‖ ≤ R) :
    Continuous (prefixStateLift f hf) := f.continuous.subtype_mk _

def prefixRestrictedField {R : ℝ} (F : PrefixTime × PrefixStateBall R → PrefixState)
    (f : PrefixSpace) (hf : ‖f‖ ≤ R) (t : ℝ) : PrefixState :=
  F (prefixProjection t, prefixStateLift f hf (prefixProjection t))

lemma prefixRestrictedField_continuous {R : ℝ}
    (F : PrefixTime × PrefixStateBall R → PrefixState) (hF : Continuous F)
    (f : PrefixSpace) (hf : ‖f‖ ≤ R) : Continuous (prefixRestrictedField F f hf) :=
  hF.comp (prefixProjection_continuous.prodMk
    ((prefixStateLift_continuous f hf).comp prefixProjection_continuous))

def prefixPicardImage {R : ℝ} (F : PrefixTime × PrefixStateBall R → PrefixState)
    (hF : Continuous F) (b : PrefixState) (f : PrefixSpace) (hf : ‖f‖ ≤ R) : PrefixSpace :=
  BoundedContinuousFunction.mkOfCompact ⟨fun t => b +
    ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f hf u, by
      have hc := prefixRestrictedField_continuous F hF f hf
      have hp : Continuous (fun t : ℝ => ∫ u : ℝ in (0 : ℝ)..t,
          prefixRestrictedField F f hf u) :=
        (intervalIntegral.differentiable_integral_of_continuous hc).continuous
      exact continuous_const.add (hp.comp continuous_subtype_val)⟩

lemma prefixPicardImage_norm {R L : ℝ}
    (F : PrefixTime × PrefixStateBall R → PrefixState) (hF : Continuous F)
    (hL : 0 ≤ L) (hb : ∀ p, ‖F p‖ ≤ L) (b : PrefixState)
    (f : PrefixSpace) (hf : ‖f‖ ≤ R) : ‖prefixPicardImage F hF b f hf‖ ≤ ‖b‖ + L := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  change ‖b + ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f hf u‖ ≤ _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ))
    (fun u _ => hb (prefixProjection u, prefixStateLift f hf (prefixProjection u)))
  have hit : L * |(t : ℝ) - 0| ≤ L := by
    rw [sub_zero, abs_of_nonneg t.property.1]
    nlinarith [t.property.2]
  apply (norm_add_le _ _).trans
  simpa only [prefixRestrictedField, add_comm] using add_le_add_left (hi.trans hit) ‖b‖

lemma prefixPicardImage_sub_norm {R : ℝ}
    (F : PrefixTime × PrefixStateBall R → PrefixState) (hF : Continuous F)
    (hLip : ∀ t a b, ‖F (t, a) - F (t, b)‖ ≤
      (1 / 2 : ℝ) * ‖(a : PrefixState) - (b : PrefixState)‖)
    (b : PrefixState) (f g : PrefixSpace) (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    ‖prefixPicardImage F hF b f hf - prefixPicardImage F hF b g hg‖ ≤
      (1 / 2 : ℝ) * ‖f - g‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  have hcf := prefixRestrictedField_continuous F hF f hf
  have hcg := prefixRestrictedField_continuous F hF g hg
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (t : ℝ)) (fun u _ => by
      have hh := hLip (prefixProjection u) (prefixStateLift f hf (prefixProjection u))
        (prefixStateLift g hg (prefixProjection u))
      exact hh.trans (mul_le_mul_of_nonneg_left
        ((f - g).norm_coe_le_norm (prefixProjection u)) (by norm_num)))
  change ‖(b + ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f hf u) -
    (b + ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F g hg u)‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hcf.intervalIntegrable 0 t) (hcg.intervalIntegrable 0 t)]
  apply hi.trans
  rw [sub_zero, abs_of_nonneg t.property.1]
  nlinarith [norm_nonneg (f - g), t.property.2]

/-- Banach produces a full continuous state curve and its actual integral
and one-sided endpoint ODE, not an assumed trajectory field. -/
theorem exists_prefix_piece_flow {R L : ℝ}
    (F : PrefixTime × PrefixStateBall R → PrefixState) (hF : Continuous F)
    (hL : 0 ≤ L) (hb : ∀ p, ‖F p‖ ≤ L)
    (hLip : ∀ t a b, ‖F (t, a) - F (t, b)‖ ≤
      (1 / 2 : ℝ) * ‖(a : PrefixState) - (b : PrefixState)‖)
    (b : PrefixState) (hR : ‖b‖ + L ≤ R) :
    ∃ (f : PrefixSpace) (hf : ‖f‖ ≤ R), ‖f‖ ≤ ‖b‖ + L ∧ f ⟨0, by norm_num⟩ = b ∧
      (∀ t : PrefixTime, f t = b +
        ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f hf u) ∧
      ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
        (F (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t := by
  let S := closedBall (0 : PrefixSpace) R
  have hRp : 0 ≤ R := (add_nonneg (norm_nonneg b) hL).trans hR
  have hnorm (f : S) : ‖(f : PrefixSpace)‖ ≤ R := by
    have hh := mem_closedBall.mp f.property
    simpa only [dist_zero_right] using hh
  let T : S → S := fun f => ⟨prefixPicardImage F hF b f (hnorm f), by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (prefixPicardImage_norm F hF hL hb b f (hnorm f)).trans hR⟩
  have hT : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    change dist (prefixPicardImage F hF b f (hnorm f))
      (prefixPicardImage F hF b g (hnorm g)) ≤ (1 / 2 : ℝ≥0) * dist (f : PrefixSpace) g
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact prefixPicardImage_sub_norm F hF hLip b f g (hnorm f) (hnorm g)
  let : Nonempty S := ⟨⟨0, mem_closedBall_self hRp⟩⟩
  let : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let f : S := hT.fixedPoint T
  have heq : prefixPicardImage F hF b f (hnorm f) = (f : PrefixSpace) :=
    congrArg Subtype.val hT.fixedPoint_isFixedPt
  have hval (t : PrefixTime) : f.val t = b +
      ∫ u : ℝ in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f (hnorm f) u := by
    exact congrArg (fun g : PrefixSpace => g t) heq.symm
  refine ⟨f, hnorm f, ?_, ?_, hval, ?_⟩
  · rw [← heq]
    exact prefixPicardImage_norm F hF hL hb b f (hnorm f)
  · simpa only [intervalIntegral.integral_same, add_zero] using hval ⟨0, by norm_num⟩
  · intro t
    have hc := prefixRestrictedField_continuous F hF f (hnorm f)
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add b
    have hw (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        (f : PrefixSpace) (prefixProjection u) = b +
          ∫ v : ℝ in (0 : ℝ)..u, prefixRestrictedField F f (hnorm f) v := by
      simpa only [prefixProjection, projIcc_of_mem zero_le_one hu] using hval ⟨u, hu⟩
    have hh := hd.hasDerivWithinAt.congr_of_mem hw t.property
    simpa only [prefixRestrictedField, prefixProjection,
      projIcc_of_mem zero_le_one t.property] using hh

end WP.Analysis.PainlevePositivePrefix

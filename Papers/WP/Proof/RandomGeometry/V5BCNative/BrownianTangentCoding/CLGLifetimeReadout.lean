import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeProperSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowLabelMatch

/-! The actual triplets in Curien–Le Gall, Proposition 3. Match the
whole compact path windows and the exact middle/two-tail minimum on
the same sample, as required for the conditional label comparison. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

abbrev CLGLifetimeTriplet (a b : ℝ) :=
  C(Icc (0:ℝ) a, ℝ) × C(Icc (0:ℝ) b, ℝ) × ℝ

/-- Initial and terminal excursion paths and the minimum between them.
The second path is read from the right endpoint of the excursion. -/
def clgFiniteLifetimeReadout (T a b : ℝ) (e : C(ℝ,ℝ)) : CLGLifetimeTriplet a b :=
  (e.comp ⟨Subtype.val,continuous_subtype_val⟩,
    e.comp ⟨fun t => T-(t:ℝ), continuous_const.sub continuous_subtype_val⟩,
    sInf (e '' Icc a (T-b)))

/-- Two BES branches and their common exterior-tail minimum, with the
left branch indexed by positive duration away from zero. -/
def clgPlaneLifetimeReadout (a b : ℝ) (X : PlaneSnakeTransientLifetime) :
    CLGLifetimeTriplet a b :=
  (X.val.val.comp ⟨Subtype.val,continuous_subtype_val⟩,
    X.val.val.comp ⟨fun t => -(t:ℝ), continuous_subtype_val.neg⟩,
    planeLifetimeCovariance X.val.val a (-b))

theorem clgPlaneLifetimeReadout_minimum (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (X : PlaneSnakeTransientLifetime) :
    (clgPlaneLifetimeReadout a b X).2.2 =
      sInf (X.val.val '' (Iic (-b) ∪ Ici a)) := by
  change sInf (X.val.val '' planeLifetimeInterval a (-b)) = _
  have hab : -b ≤ a := by linarith
  rw [planeLifetimeInterval, ite_eq_right (not_le.mpr (mul_neg_of_pos_of_neg ha (neg_neg_of_pos hb))),
    min_eq_right hab,max_eq_left hab]

private theorem measurable_finiteLifetimeCompactMinimum (a b : ℝ) (hab : a ≤ b) :
    Measurable (fun e : C(ℝ,ℝ) => sInf (e '' Icc a b)) := by
  apply measurable_of_Iio
  intro w
  have hClosed : IsClosed {e : C(ℝ,ℝ) | w ≤ sInf (e '' Icc a b)} := by
    have hEq : {e : C(ℝ,ℝ) | w ≤ sInf (e '' Icc a b)} =
        ⋂ t : Icc a b, {e : C(ℝ,ℝ) | w ≤ e t} := by
      ext e
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · exact fun he t => he.trans (csInf_le (isCompact_Icc.image e.continuous).bddBelow
          ⟨t,t.property,rfl⟩)
      · refine fun h => le_csInf ⟨e a,a,⟨le_rfl,hab⟩,rfl⟩ ?_
        rintro _ ⟨t,ht,rfl⟩
        exact h ⟨t,ht⟩
    rw [hEq]
    refine isClosed_iInter fun (t : Icc a b) => ?_
    exact isClosed_le continuous_const (by fun_prop)
  change MeasurableSet {e : C(ℝ,ℝ) | sInf (e '' Icc a b) < w}
  simpa only [Set.compl_ofPred,not_le] using hClosed.measurableSet.compl

theorem measurable_clgFiniteLifetimeReadout (T a b : ℝ) (h : a+b ≤ T) :
    Measurable (clgFiniteLifetimeReadout T a b) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact ContinuousMap.measurable_iff_eval.mpr
      (fun t => ContinuousMap.measurable_eval (t:ℝ))
  · exact ContinuousMap.measurable_iff_eval.mpr
      (fun t => ContinuousMap.measurable_eval (T-(t:ℝ)))
  · exact measurable_finiteLifetimeCompactMinimum a (T-b) (by linarith)

theorem measurable_clgPlaneLifetimeReadout (a b : ℝ) :
    Measurable (clgPlaneLifetimeReadout a b) := by
  have hVal : Measurable (fun X : PlaneSnakeTransientLifetime => X.val.val) :=
    measurable_subtype_coe.comp measurable_subtype_coe
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_
    ((measurable_planeLifetimeCovariance a (-b)).comp measurable_subtype_coe))
  · exact ContinuousMap.measurable_iff_eval.mpr
      (fun t => (ContinuousMap.measurable_eval (t:ℝ)).comp hVal)
  · exact ContinuousMap.measurable_iff_eval.mpr
      (fun t => (ContinuousMap.measurable_eval (-(t:ℝ))).comp hVal)

/-- Equality in the published triplet variables gives precisely the
same lifetime-window and gap-minimum conditions as the original
measure-preserving tangent proof. -/
theorem clg_lifetime_match_of_equal_readout
    (T a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : a+b < T)
    (e : C(ℝ,ℝ)) (X : PlaneSnakeTransientLifetime)
    (hEq : clgFiniteLifetimeReadout T a b e = clgPlaneLifetimeReadout a b X) :
    (∀ t ∈ finiteEndWindows T a (T-b), e t = X.val.val (tangentTime T a t)) ∧
    sInf (e '' Icc a (T-b)) = sInf (X.val.val '' (Iic ((T-b)-T) ∪ Ici a)) := by
  constructor
  · intro t ht
    rcases ht with ht | ht
    · let q : Icc (0:ℝ) a := ⟨t,ht⟩
      rw [tangentTime_of_first ht]
      exact congrArg (fun p : CLGLifetimeTriplet a b => p.1 q) hEq
    · let q : Icc (0:ℝ) b := ⟨T-t,by constructor <;> linarith [ht.1,ht.2]⟩
      have hSec := congrArg (fun p : CLGLifetimeTriplet a b => p.2.1 q) hEq
      change e (T-(T-t)) = X.val.val (-(T-t)) at hSec
      rw [tangentTime_of_last (by linarith : a < T-b) ht]
      rw [show T-(T-t)=t by ring, show -(T-t)=t-T by ring] at hSec
      exact hSec
  · have he := congrArg (fun p : CLGLifetimeTriplet a b => p.2.2) hEq
    rw [clgPlaneLifetimeReadout_minimum a b ha hb] at he
    rw [show (T-b)-T = -b by ring]
    exact he

end WP.V5.Brownian.TangentCoding

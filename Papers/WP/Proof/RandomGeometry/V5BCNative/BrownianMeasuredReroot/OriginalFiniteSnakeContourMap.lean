import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteContourLabelRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeTreeLabels

/-! Measurable recoding of the original normalized snake paths at a fixed
contour time, with deterministic metric and conditional covariance formulas. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval ContinuousMap ENNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- The rooted lifetime paths on which cyclic recoding gives a continuous
lifetime. -/
def rootedUnitContourLifetimes : Set C(ℝ, ℝ) :=
  {e | e 0 = 0 ∧ e 1 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x}

theorem measurableSet_rootedUnitContourLifetimes :
    MeasurableSet rootedUnitContourLifetimes := by
  have hNonnegative : IsClosed {e : C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x} := by
    have hEq : {e : C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x} =
        ⋂ x : I, {e : C(ℝ, ℝ) | 0 ≤ e x} := by
      ext e
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [hEq]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  exact (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
    ((measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const).inter
      hNonnegative.measurableSet)

/-- Rotate the actual rooted lifetime, extended constantly outside duration
one. The measurable piecewise extension uses the zero lifetime outside the
domain of rooted paths. -/
def recodeUnitContourLifetime (r : I) (e : C(ℝ, ℝ)) : C(ℝ, ℝ) := by
  classical
  exact if he : e ∈ rootedUnitContourLifetimes then
    extendDurationPath zero_le_one
      ⟨fun x => rerootedUnitContourLifetime r e x,
        (rerootedUnitContourLifetime_rooted e he.1 he.2.1 he.2.2 r).1.comp
          continuous_subtype_val⟩
  else 0

theorem recodeUnitContourLifetime_apply_mem (r t : I) (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) :
    recodeUnitContourLifetime r e t = rerootedUnitContourLifetime r e t := by
  rw [recodeUnitContourLifetime, dite_eq_left he]
  change rerootedUnitContourLifetime r e (projIcc 0 1 zero_le_one (t : ℝ)) = _
  rw [projIcc_of_mem zero_le_one t.property]

theorem measurable_recodeUnitContourLifetime (r : I) :
    Measurable (recodeUnitContourLifetime r) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let a : I := projIcc 0 1 zero_le_one t
  let x : ℝ := finiteContourRotate r a
  have hEq : (fun e => recodeUnitContourLifetime r e t) =
      rootedUnitContourLifetimes.piecewise (fun e => intervalLabelCost e r x) (fun _ => 0) := by
    funext e
    by_cases he : e ∈ rootedUnitContourLifetimes
    · rw [recodeUnitContourLifetime, dite_eq_left he]
      simp only [Set.piecewise, he, ite_true]
      change rotatedUnitContourLabels r (intervalLabelCost e r) a = intervalLabelCost e r x
      exact rotatedUnitContourLabels_apply r (intervalLabelCost e r) a
    · rw [recodeUnitContourLifetime, dite_eq_right he]
      simp only [Set.piecewise, he, ite_false]
      rfl
  rw [hEq]
  apply Measurable.piecewise measurableSet_rootedUnitContourLifetimes _ measurable_const
  exact (continuous_intervalLabelCost.comp
    (show Continuous (fun e : C(ℝ, ℝ) => (e, ((r : ℝ), x))) by fun_prop)).measurable

/-- Rotate and recenter the actual label path, extended constantly outside
duration one. -/
def recodeUnitContourLabels (r : I) (z : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  if hz : z 1 = z 0 then
    extendDurationPath zero_le_one
      ⟨fun x => rotatedUnitContourLabels r z x - z r,
        ((continuous_rotatedUnitContourLabels r z z.continuous hz).sub continuous_const).comp
          continuous_subtype_val⟩
  else 0

theorem recodeUnitContourLabels_apply_mem (r t : I) (z : C(ℝ, ℝ)) (hz : z 1 = z 0) :
    recodeUnitContourLabels r z t = rotatedUnitContourLabels r z t - z r := by
  rw [recodeUnitContourLabels, dite_eq_left hz]
  change rotatedUnitContourLabels r z (projIcc 0 1 zero_le_one (t : ℝ)) - z r = _
  rw [projIcc_of_mem zero_le_one t.property]

theorem measurable_recodeUnitContourLabels (r : I) : Measurable (recodeUnitContourLabels r) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let a : I := projIcc 0 1 zero_le_one t
  let x : ℝ := finiteContourRotate r a
  let S : Set C(ℝ, ℝ) := {z | z 1 = z 0}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 1) (ContinuousMap.measurable_eval 0)
  have hEq : (fun z => recodeUnitContourLabels r z t) =
      S.piecewise (fun z => z x - z r) (fun _ => 0) := by
    funext z
    by_cases hz : z ∈ S
    · rw [recodeUnitContourLabels, dite_eq_left (show z 1 = z 0 from hz)]
      simp only [Set.piecewise, hz, ite_true]
      change rotatedUnitContourLabels r z a - z r = z x - z r
      exact congrArg (fun y : ℝ => y - z r) (rotatedUnitContourLabels_apply r z a)
    · rw [recodeUnitContourLabels, dite_eq_right (show z 1 ≠ z 0 from hz)]
      simp only [Set.piecewise, hz, ite_false]
      rfl
  rw [hEq]
  exact ((ContinuousMap.measurable_eval x).sub (ContinuousMap.measurable_eval (r : ℝ))).piecewise hS
    measurable_const

/-- The deterministic fixed-time recoding of the two original normalized
finite snake coordinates. -/
def recodeUnitFiniteSnake (r : I) (w : C(ℝ, ℝ) × C(ℝ, ℝ)) : C(ℝ, ℝ) × C(ℝ, ℝ) :=
  (recodeUnitContourLifetime r w.1, recodeUnitContourLabels r w.2)

theorem measurable_recodeUnitFiniteSnake (r : I) : Measurable (recodeUnitFiniteSnake r) :=
  ((measurable_recodeUnitContourLifetime r).comp measurable_fst).prodMk
    ((measurable_recodeUnitContourLabels r).comp measurable_snd)

private theorem finiteLifetimeCovariance_eqOn_unit {e E : ℝ → ℝ}
    (h : EqOn e E (Icc (0 : ℝ) 1)) (s t : I) :
    finiteLifetimeCovariance e s t = finiteLifetimeCovariance E s t := by
  change sInf (e '' uIcc (s : ℝ) t) = sInf (E '' uIcc (s : ℝ) t)
  exact congrArg sInf (image_congr (fun x hx => h (uIcc_subset_Icc s.property t.property hx)))

/-- Ordinary finite lifetime covariance after rerooting equals the
four-term increment covariance of the original label evaluations. -/
theorem finiteLifetimeCovariance_recodeUnitContourLifetime (r s t : I) (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) :
    finiteLifetimeCovariance (recodeUnitContourLifetime r e) s t =
      finiteLifetimeCovariance e (finiteContourRotate r s) (finiteContourRotate r t) -
        finiteLifetimeCovariance e (finiteContourRotate r s) r -
        finiteLifetimeCovariance e r (finiteContourRotate r t) +
        finiteLifetimeCovariance e r r := by
  let u := finiteContourRotate r s
  let v := finiteContourRotate r t
  let E := rerootedUnitContourLifetime r e
  have h := intervalLabelCost_reroot_unit e e.continuous he.1 he.2.1 he.2.2 r s t u v rfl rfl
  have hs : E s = intervalLabelCost e r u := rotatedUnitContourLabels_apply r _ s
  have ht : E t = intervalLabelCost e r v := rotatedUnitContourLabels_apply r _ t
  have hC : finiteLifetimeCovariance (recodeUnitContourLifetime r e) s t =
      finiteLifetimeCovariance E s t :=
    finiteLifetimeCovariance_eqOn_unit
      (fun x hx => recodeUnitContourLifetime_apply_mem r ⟨x, hx⟩ e he) s t
  change intervalLabelCost E s t = intervalLabelCost e u v at h
  rw [hC]
  have hSymm : finiteLifetimeCovariance e r u = finiteLifetimeCovariance e u r := by
    rw [finiteLifetimeCovariance, finiteLifetimeCovariance, uIcc_comm]
  have hSelf : finiteLifetimeCovariance e r r = e r := by
    change sInf ((e : ℝ → ℝ) '' uIcc (r : ℝ) r) = e r
    rw [uIcc_self, image_singleton, csInf_singleton]
  change E s + E t - 2 * finiteLifetimeCovariance E s t =
    e u + e v - 2 * finiteLifetimeCovariance e u v at h
  change E s = e r + e u - 2 * finiteLifetimeCovariance e r u at hs
  change E t = e r + e v - 2 * finiteLifetimeCovariance e r v at ht
  change finiteLifetimeCovariance E s t =
    finiteLifetimeCovariance e u v - finiteLifetimeCovariance e u r -
      finiteLifetimeCovariance e r v + finiteLifetimeCovariance e r r
  linarith only [h, hs, ht, hSymm, hSelf]

/-- The measurable path map preserves the original chain distances at
the rotated contour times on the rooted and seam-compatible paths. -/
theorem recodeUnitFiniteSnake_chainEDistance (r : I) (w : C(ℝ, ℝ) × C(ℝ, ℝ))
    (he : w.1 ∈ rootedUnitContourLifetimes) (hz : w.2 1 = w.2 0) (s t : I) :
    chainEDistance (finiteTreeSame 1 (recodeUnitFiniteSnake r w).1)
        (finiteCost 1 (recodeUnitFiniteSnake r w).2) s t =
      chainEDistance (finiteTreeSame 1 w.1) (finiteCost 1 w.2)
        (finiteContourRotate r s) (finiteContourRotate r t) := by
  let E := rerootedUnitContourLifetime r w.1
  let Z : ℝ → ℝ := fun x => rotatedUnitContourLabels r w.2 x - w.2 r
  have hLife : EqOn (recodeUnitContourLifetime r w.1) E (Icc (0 : ℝ) 1) :=
    fun x hx => recodeUnitContourLifetime_apply_mem r ⟨x, hx⟩ w.1 he
  have hLabels : EqOn (recodeUnitContourLabels r w.2) Z (Icc (0 : ℝ) 1) :=
    fun x hx => recodeUnitContourLabels_apply_mem r ⟨x, hx⟩ w.2 hz
  have hTree : finiteTreeSame 1 (recodeUnitFiniteSnake r w).1 = finiteTreeSame 1 E := by
    funext u v
    apply propext
    unfold finiteTreeSame
    change recodeUnitContourLifetime r w.1 u + recodeUnitContourLifetime r w.1 v -
        2 * finiteLifetimeCovariance (recodeUnitContourLifetime r w.1) u v = 0 ↔
      E u + E v - 2 * finiteLifetimeCovariance E u v = 0
    rw [hLife u.property, hLife v.property, finiteLifetimeCovariance_eqOn_unit hLife u v]
  have hCost : finiteCost 1 (recodeUnitFiniteSnake r w).2 = finiteCost 1 Z := by
    funext u v
    exact congrArg ENNReal.ofReal (circleLabelCost_eqOn_unit hLabels u v)
  rw [hTree, hCost]
  exact finiteContourChainEDistance_rotate_original_lifetime_and_labels
    r w.1 w.2 he.1 he.2.1 he.2.2 hz s t

/-- For the exact original normalized snake law the same measurable map
implements the required chain-distance rotation almost surely. -/
theorem normalizedFiniteSnakeLaw_ae_recodeUnitFiniteSnake_chainEDistance (r : I) :
    ∀ᵐ w ∂normalizedFiniteSnakeLaw.toMeasure, ∀ s t : I,
      chainEDistance (finiteTreeSame 1 (recodeUnitFiniteSnake r w).1)
          (finiteCost 1 (recodeUnitFiniteSnake r w).2) s t =
        chainEDistance (finiteTreeSame 1 w.1) (finiteCost 1 w.2)
          (finiteContourRotate r s) (finiteContourRotate r t) := by
  have hLife : ∀ᵐ e ∂normalizedFiniteSnakeLaw.toMeasure.fst, e ∈ rootedUnitContourLifetimes := by
    rw [normalizedFiniteSnakeLaw_fst]
    filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
      ae_holder_normalizedExcursionRadialBridgeLaw] with e hen h
    exact ⟨hen.1, hen.2, h.1⟩
  have hRoot : ∀ᵐ w ∂normalizedFiniteSnakeLaw.toMeasure, w.1 ∈ rootedUnitContourLifetimes :=
    ae_of_ae_map measurable_fst.aemeasurable hLife
  filter_upwards [hRoot, normalizedFiniteSnakeLaw_ae_root_labels] with w he hz
  exact recodeUnitFiniteSnake_chainEDistance r w he (hz.2.trans hz.1.symm)

end WP.V5.Brownian.MeasuredReroot

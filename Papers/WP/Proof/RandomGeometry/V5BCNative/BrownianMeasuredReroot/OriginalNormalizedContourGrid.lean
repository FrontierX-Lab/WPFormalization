import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourGridAnchorRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalFiniteSnakeContourMap

/-! The complete finite grid variables are read directly from the
original continuous lifetime, before and after the exact contour change. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- The original measured lifetime readout uses the actual anchor
heights and infima of the successive original subintervals. -/
def readNormalizedContourGrid (n : ℕ) (a : Fin (n + 2) → I) (e : C(ℝ, ℝ)) :
    ContourGridAnchorData n :=
  (e (a 0 : ℝ), fun i => e (a i.succ : ℝ),
    fun i => finiteLifetimeCovariance e (a i.castSucc : ℝ) (a i.succ : ℝ))

theorem measurable_readNormalizedContourGrid (n : ℕ) (a : Fin (n + 2) → I) :
    Measurable (readNormalizedContourGrid n a) := by
  refine (ContinuousMap.measurable_eval (a 0 : ℝ)).prodMk ?_
  refine (measurable_pi_iff.mpr (fun i : Fin (n + 1) =>
    ContinuousMap.measurable_eval (a i.succ : ℝ))).prodMk ?_
  apply measurable_pi_iff.mpr
  intro i
  exact (continuous_finiteLifetimeCovariance.comp
    (show Continuous (fun e : C(ℝ, ℝ) => (e, ((a i.castSucc : ℝ), (a i.succ : ℝ)))) by
      fun_prop)).measurable

private def shiftInteriorTime {r v : I} (h : r ≤ v) : I :=
  ⟨(v : ℝ) - r, sub_nonneg.mpr h, (sub_le_self _ r.property.1).trans v.property.2⟩

private def shiftTerminalTime (r : I) : I :=
  ⟨1 - (r : ℝ), sub_nonneg.mpr r.property.2, sub_le_self _ r.property.1⟩

/-- Move the start to the original first interior anchor. Its successive
anchors precede the terminal occurrence of the old root. -/
def rerootedNormalizedContourGridTimes (n : ℕ) (a : Fin (n + 2) → I) (ha : Monotone a) :
    Fin (n + 2) → I :=
  Fin.snoc (fun i => shiftInteriorTime (ha (Fin.zero_le i.succ))) (shiftTerminalTime (a 0))

private theorem finiteContourRotate_shiftInteriorTime {r v : I} (h : r ≤ v) :
    finiteContourRotate r (shiftInteriorTime h) = v := by
  apply Subtype.ext
  change (if (r : ℝ) + ((v : ℝ) - r) ≤ 1 then (r : ℝ) + ((v : ℝ) - r)
    else (r : ℝ) + ((v : ℝ) - r) - 1) = (v : ℝ)
  rw [add_comm (r : ℝ), sub_add_cancel, ite_eq_left v.property.2]

private theorem finiteContourRotate_shiftTerminalTime (r : I) :
    finiteContourRotate r (shiftTerminalTime r) = 1 := by
  apply Subtype.ext
  change (if (r : ℝ) + (1 - (r : ℝ)) ≤ 1 then (r : ℝ) + (1 - (r : ℝ))
    else (r : ℝ) + (1 - (r : ℝ)) - 1) = (1 : ℝ)
  rw [add_comm (r : ℝ), sub_add_cancel, ite_eq_left le_rfl]

private theorem finiteLifetimeCovariance_symmetric (e : C(ℝ, ℝ)) (s t : ℝ) :
    finiteLifetimeCovariance e s t = finiteLifetimeCovariance e t s := by
  change sInf ((e : ℝ → ℝ) '' uIcc s t) = sInf ((e : ℝ → ℝ) '' uIcc t s)
  rw [uIcc_comm]

private theorem finiteLifetimeCovariance_self_readout (e : C(ℝ, ℝ)) (s : ℝ) :
    finiteLifetimeCovariance e s s = e s := by
  change sInf ((e : ℝ → ℝ) '' uIcc s s) = e s
  rw [uIcc_self, image_singleton, csInf_singleton]

private theorem finiteLifetimeCovariance_terminal (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (v : I) :
    finiteLifetimeCovariance e v 1 = 0 := by
  have hBounds : BddBelow ((e : ℝ → ℝ) '' Icc (v : ℝ) 1) :=
    (isCompact_Icc.image e.continuous).bddBelow
  have hZero : (0 : ℝ) ∈ (e : ℝ → ℝ) '' Icc (v : ℝ) 1 :=
    ⟨1, ⟨v.property.2, le_rfl⟩, he.2.1⟩
  change sInf ((e : ℝ → ℝ) '' uIcc (v : ℝ) 1) = 0
  rw [uIcc_of_le v.property.2]
  refine le_antisymm (csInf_le hBounds hZero) (le_csInf ⟨0, hZero⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact he.2.2 w ⟨v.property.1.trans hw.1, hw.2⟩

private theorem recodeUnitContourLifetime_height (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) (r v : I) :
    recodeUnitContourLifetime r e v = intervalLabelCost e r (finiteContourRotate r v) := by
  rw [recodeUnitContourLifetime_apply_mem r v e he]
  exact rotatedUnitContourLabels_apply r (intervalLabelCost e r) v

private theorem contourGridRunningMinimum_readout (n : ℕ) (a : Fin (n + 2) → I)
    (ha : Monotone a) (e : C(ℝ, ℝ)) (i : Fin (n + 1)) :
    contourGridRunningMinimum n (readNormalizedContourGrid n a e) i =
      finiteLifetimeCovariance e (a 0 : ℝ) (a i.succ : ℝ) := by
  let tail (j : Fin (n + 1)) : ℝ := a j.succ
  have hTail : Monotone tail := fun _ _ h => ha (Fin.succ_le_succ_iff.mpr h)
  have hFirst : (a 0 : ℝ) ≤ tail 0 := ha (Fin.zero_le _)
  have h := contourRunningMinimum_eq_original_covariance e (a 0 : ℝ) tail hTail hFirst i
  have hCast (j : Fin n) : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
  change contourRunningMinimum n
      (finiteLifetimeCovariance e (a 0 : ℝ) (a ((0 : Fin (n + 1)).succ) : ℝ),
        fun j => finiteLifetimeCovariance e (a j.succ.castSucc : ℝ) (a j.succ.succ : ℝ)) i =
    finiteLifetimeCovariance e (a 0 : ℝ) (a i.succ : ℝ)
  simpa only [tail, ← hCast] using h

/-- The exact finite coordinate rotation agrees with the original
lifetime recoding at every ordered choice of anchor times. -/
theorem readNormalizedContourGrid_recode (n : ℕ) (a : Fin (n + 2) → I)
    (ha : Monotone a) (e : C(ℝ, ℝ)) (he : e ∈ rootedUnitContourLifetimes) :
    readNormalizedContourGrid n (rerootedNormalizedContourGridTimes n a ha)
        (recodeUnitContourLifetime (a 0) e) =
      rotateContourGridAnchors n (readNormalizedContourGrid n a e) := by
  let p := readNormalizedContourGrid n a e
  let q := rotateContourGridAnchors n p
  let b := rerootedNormalizedContourGridTimes n a ha
  let E := recodeUnitContourLifetime (a 0) e
  have hTime (i : Fin (n + 1)) : finiteContourRotate (a 0) (b i.castSucc) = a i.succ := by
    unfold b rerootedNormalizedContourGridTimes
    rw [Fin.snoc_castSucc]
    exact finiteContourRotate_shiftInteriorTime _
  have hEndTime : finiteContourRotate (a 0) (b (Fin.last (n + 1))) = 1 := by
    unfold b rerootedNormalizedContourGridTimes
    rw [Fin.snoc_last]
    exact finiteContourRotate_shiftTerminalTime _
  have hHeight (i : Fin (n + 1)) :
      E (b i.castSucc : ℝ) = contourGridHeights n q i.castSucc := by
    change recodeUnitContourLifetime (a 0) e (b i.castSucc) = _
    rw [recodeUnitContourLifetime_height e he, hTime, rotateContourGridAnchors_height,
      contourGridRunningMinimum_readout n a ha e i]
    change intervalLabelCost e (a 0 : ℝ) (a i.succ : ℝ) =
      e (a 0 : ℝ) + e (a i.succ : ℝ) - 2 * finiteLifetimeCovariance e (a 0 : ℝ) (a i.succ : ℝ)
    rfl
  have hEndHeight : E (b (Fin.last (n + 1)) : ℝ) = contourGridHeights n q (Fin.last (n + 1)) := by
    change recodeUnitContourLifetime (a 0) e (b (Fin.last (n + 1))) = _
    rw [recodeUnitContourLifetime_height e he, hEndTime, rotateContourGridAnchors_height_last]
    change intervalLabelCost e (a 0 : ℝ) 1 = e (a 0 : ℝ)
    change e (a 0 : ℝ) + e 1 - 2 * finiteLifetimeCovariance e (a 0 : ℝ) 1 = _
    rw [finiteLifetimeCovariance_terminal e he, he.2.1, mul_zero, add_zero, sub_zero]
  have hAllHeights (i : Fin (n + 2)) : E (b i : ℝ) = contourGridHeights n q i :=
    Fin.lastCases hEndHeight hHeight i
  apply Prod.ext
  · exact hAllHeights 0
  apply Prod.ext
  · funext i
    exact hAllHeights i.succ
  · funext i
    change finiteLifetimeCovariance E (b i.castSucc : ℝ) (b i.succ : ℝ) = q.2.2 i
    rw [finiteLifetimeCovariance_recodeUnitContourLifetime _ _ _ e he, hTime,
      finiteLifetimeCovariance_self_readout]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, hEndTime]
      change finiteLifetimeCovariance e (a (Fin.last (n + 1)) : ℝ) 1 -
        finiteLifetimeCovariance e (a (Fin.last (n + 1)) : ℝ) (a 0 : ℝ) -
        finiteLifetimeCovariance e (a 0 : ℝ) 1 + e (a 0 : ℝ) = q.2.2 (Fin.last n)
      rw [finiteLifetimeCovariance_terminal e he, finiteLifetimeCovariance_terminal e he,
        zero_sub, sub_zero, rotateContourGridAnchors_minimum_last,
        contourGridRunningMinimum_readout n a ha e, ← Fin.succ_last,
        finiteLifetimeCovariance_symmetric e (a (Fin.last n).succ : ℝ) (a 0 : ℝ)]
      change -finiteLifetimeCovariance e (a 0 : ℝ) (a (Fin.last n).succ : ℝ) + e (a 0 : ℝ) =
        e (a 0 : ℝ) - finiteLifetimeCovariance e (a 0 : ℝ) (a (Fin.last n).succ : ℝ)
      ring
    · have hCast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [hCast, hTime, rotateContourGridAnchors_minimum,
        contourGridRunningMinimum_readout n a ha e j.castSucc,
        contourGridRunningMinimum_readout n a ha e j.succ, ← hCast,
        finiteLifetimeCovariance_symmetric e (a j.castSucc.succ : ℝ) (a 0 : ℝ)]
      change _ = e (a 0 : ℝ) -
        (finiteLifetimeCovariance e (a 0 : ℝ) (a j.castSucc.succ : ℝ) +
          finiteLifetimeCovariance e (a 0 : ℝ) (a j.succ.succ : ℝ) -
            finiteLifetimeCovariance e (a j.succ.castSucc : ℝ) (a j.succ.succ : ℝ))
      rw [← hCast]
      ring

end WP.V5.Brownian.MeasuredReroot

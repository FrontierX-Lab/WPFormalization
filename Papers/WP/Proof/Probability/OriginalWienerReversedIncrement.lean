import Papers.WP.Proof.Probability.OriginalWienerVectorBridge

/-! Reverse the actual compact Wiener increments on an interval. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev WienerPath := C(ℝ≥0,ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

/-- Read the original increments backwards from the actual endpoint. -/
def reversedWienerIncrement (b : ℝ≥0) (w : WienerPath) : C(Iic b,ℝ) :=
  ⟨fun t => w b - w (b-t.val), by fun_prop⟩

theorem measurable_reversedWienerIncrement (b : ℝ≥0) :
    Measurable (reversedWienerIncrement b) := by
  let _ : CompactSpace (Iic b) := compact_wienerTime b
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval b).sub (ContinuousMap.measurable_eval (b-t.val))

/-- The backward increments of the original compact Wiener path have
its original forward compact Wiener law. -/
theorem original_reversedWienerIncrement_law (b : ℝ≥0) :
    W.map (reversedWienerIncrement b) = W.map (wienerPast b) := by
  classical
  let _ : CompactSpace (Iic b) := compact_wienerTime b
  let hW := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  let B (t : ℝ≥0) (w : WienerPath) := w t
  have hF : IsGaussianProcess (fun t w => reversedWienerIncrement b w t) W := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    intro t
    let I : Finset ℝ≥0 := {b,b-t.val}
    let E (s : ℝ≥0) (hs : s ∈ I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨s,hs⟩
    refine ⟨I,E b (by simp [I]) - E (b-t.val) (by simp [I]),?_⟩
    simp [E,reversedWienerIncrement]
  have hG : IsGaussianProcess (fun t w => wienerPast b w t) W :=
    hW.isGaussianProcess.comp_right Subtype.val
  apply gaussian_continuous_readout_law_eq W W (reversedWienerIncrement b) (wienerPast b)
    (measurable_reversedWienerIncrement b) (measurable_wienerPast b) hF hG
  · intro t
    change (∫ w, B b w - B (b-t.val) w ∂W) = ∫ w, B t.val w ∂W
    rw [integral_sub (hW.integrable_eval b) (hW.integrable_eval (b-t.val))]
    simp only [B,hW.integral_eval,sub_zero]
  · intro u v
    let x := b-u.val
    let y := b-v.val
    have hLp (r : ℝ≥0) : MemLp (B r) 2 W := (hW.hasLaw_eval r).hasGaussianLaw.memLp_two
    have hCov (r s : ℝ≥0) : cov[B r,B s;W] = min (r:ℝ) (s:ℝ) := by
      simpa only [B,NNReal.coe_min] using hW.covariance_eval r s
    change cov[B b - B x,B b - B y;W] = cov[B u.val,B v.val;W]
    rw [covariance_sub_left (hLp b) (hLp x) ((hLp b).sub (hLp y)),
      covariance_sub_right (hLp b) (hLp b) (hLp y),
      covariance_sub_right (hLp x) (hLp b) (hLp y),
      hCov,hCov,hCov,hCov,hCov,min_self]
    have hx : (x:ℝ) ≤ (b:ℝ) := by exact_mod_cast (tsub_le_self : x ≤ b)
    have hy : (y:ℝ) ≤ (b:ℝ) := by exact_mod_cast (tsub_le_self : y ≤ b)
    rw [min_eq_right hy,min_eq_left hx]
    dsimp [x,y]
    rw [NNReal.coe_sub u.property,NNReal.coe_sub v.property]
    rcases le_total (u.val:ℝ) (v.val:ℝ) with h | h
    · rw [min_eq_left h,min_eq_right (sub_le_sub_left h _)]
      ring
    · rw [min_eq_right h,min_eq_left (sub_le_sub_left h _)]
      ring

/-- Simultaneously reverse the compact paths of all three actual
coordinate Wiener processes. -/
theorem original_reversedWienerCoordinates_law (b : ℝ≥0) :
    radialWienerCoordinatesLaw.map (fun B i => reversedWienerIncrement b (B i)) =
      radialWienerCoordinatesLaw.map (fun B i => wienerPast b (B i)) := by
  unfold radialWienerCoordinatesLaw
  rw [Measure.pi_map_pi (f := fun _ : Fin 3 => reversedWienerIncrement b)
    (fun _ => (measurable_reversedWienerIncrement b).aemeasurable),
    Measure.pi_map_pi (f := fun _ : Fin 3 => wienerPast b)
    (fun _ => (measurable_wienerPast b).aemeasurable)]
  simp only [original_reversedWienerIncrement_law]

/-- Read the original path backward from time `T`, subtracting its
terminal value. The parameter remains physical time on `[0,T]`. -/
def wienerReverseTail (T : ℝ≥0) (w : WienerPath) : C(Iic T, ℝ) :=
  -reversedWienerIncrement T w

@[simp] theorem wienerReverseTail_apply (T : ℝ≥0) (w : WienerPath) (r : Iic T) :
    wienerReverseTail T w r = w (T-r.val) - w T := by
  change -(w T - w (T-r.val)) = w (T-r.val) - w T
  exact neg_sub _ _

private theorem measurable_neg_compactWienerPath (T : ℝ≥0) :
    Measurable (fun w : C(Iic T, ℝ) => -w) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval t).neg

theorem measurable_wienerReverseTail (T : ℝ≥0) :
    Measurable (wienerReverseTail T) :=
  (measurable_neg_compactWienerPath T).comp (measurable_reversedWienerIncrement T)

private theorem original_wienerPast_neg_law (T : ℝ≥0) :
    W.map (fun w => -wienerPast T w) = W.map (wienerPast T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  let B := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  let N := B.neg
  have hN : IsGaussianProcess (fun (t : Iic T) (w : WienerPath) => -w t.val) W :=
    N.isGaussianProcess.comp_right Subtype.val
  have hB : IsGaussianProcess (fun (t : Iic T) (w : WienerPath) => w t.val) W :=
    B.isGaussianProcess.comp_right Subtype.val
  apply gaussian_continuous_readout_law_eq W W (fun w => -wienerPast T w) (wienerPast T)
    ((measurable_neg_compactWienerPath T).comp (measurable_wienerPast T))
    (measurable_wienerPast T) hN hB
  · intro t
    exact (N.integral_eval t.val).trans (B.integral_eval t.val).symm
  · intro s t
    exact (N.covariance_fun_eval s.val t.val).trans (B.covariance_fun_eval s.val t.val).symm

/-- The signed backward tail has the same Borel law as the original
forward compact Wiener path on the same interval. -/
theorem original_wienerReverseTail_law (T : ℝ≥0) :
    W.map (wienerReverseTail T) = W.map (wienerPast T) := by
  let N : C(Iic T, ℝ) → C(Iic T, ℝ) := fun w => -w
  have hN : Measurable N := measurable_neg_compactWienerPath T
  change W.map (N ∘ reversedWienerIncrement T) = _
  rw [← Measure.map_map hN (measurable_reversedWienerIncrement T),
    original_reversedWienerIncrement_law T, Measure.map_map hN (measurable_wienerPast T)]
  exact original_wienerPast_neg_law T

/-- Simultaneous signed reversal on the three original independent
coordinate paths, at the actual physical time `T`. -/
theorem original_wienerReverseCoordinateTail_law (T : ℝ≥0) :
    radialWienerCoordinatesLaw.map (fun B i => wienerReverseTail T (B i)) =
      radialWienerCoordinatesLaw.map (fun B i => wienerPast T (B i)) := by
  unfold radialWienerCoordinatesLaw
  rw [Measure.pi_map_pi (f := fun _ : Fin 3 => wienerReverseTail T)
    (fun _ => (measurable_wienerReverseTail T).aemeasurable),
    Measure.pi_map_pi (f := fun _ : Fin 3 => wienerPast T)
      (fun _ => (measurable_wienerPast T).aemeasurable)]
  simp only [original_wienerReverseTail_law]

/-- Center a compact path by removing its linear terminal profile. -/
def centerCompactWienerPath (T : ℝ≥0) (w : C(Iic T, ℝ)) : C(Iic T, ℝ) :=
  ⟨fun r => w r - ((r.val : ℝ) / (T : ℝ)) * w ⟨T, mem_Iic.mpr le_rfl⟩, by
    have h : Continuous (fun r : Iic T => (r.val : ℝ) / (T : ℝ)) := by fun_prop
    exact w.continuous.sub (h.mul continuous_const)⟩

theorem measurable_centerCompactWienerPath (T : ℝ≥0) :
    Measurable (centerCompactWienerPath T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  exact ContinuousMap.measurable_iff_eval.mpr fun r =>
    (ContinuousMap.measurable_eval r).sub
      (measurable_const.mul (ContinuousMap.measurable_eval (⟨T, mem_Iic.mpr le_rfl⟩ : Iic T)))

/-- With the positive backward increment convention, centering produces
the negative of the original centered residual at reversed time. -/
theorem centered_reversedWienerIncrement_apply (T : ℝ≥0) (hT : 0 < T)
    (w : WienerPath) (hw : w 0 = 0) (r : Iic T) :
    centerCompactWienerPath T (reversedWienerIncrement T w) r =
      -wienerCompactBridge T w ⟨T-r.val, mem_Iic.mpr tsub_le_self⟩ := by
  change w T - w (T-r.val) - ((r.val : ℝ)/(T:ℝ)) * (w T - w (T-T)) =
    -(w (T-r.val) - (↑(T-r.val):ℝ)/(T:ℝ) * w T)
  rw [tsub_self, hw, sub_zero, NNReal.coe_sub r.property]
  have hTN : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

/-- With the terminal-subtracted tail convention, centering is precisely
the original centered residual at reversed time. -/
theorem centered_wienerReverseTail_apply (T : ℝ≥0) (hT : 0 < T)
    (w : WienerPath) (hw : w 0 = 0) (r : Iic T) :
    centerCompactWienerPath T (wienerReverseTail T w) r =
      wienerCompactBridge T w ⟨T-r.val, mem_Iic.mpr tsub_le_self⟩ := by
  change -(reversedWienerIncrement T w r) - ((r.val : ℝ)/(T:ℝ)) *
      (-(reversedWienerIncrement T w ⟨T, mem_Iic.mpr le_rfl⟩)) =
    wienerCompactBridge T w ⟨T-r.val, mem_Iic.mpr tsub_le_self⟩
  calc
    -(reversedWienerIncrement T w r) - ((r.val : ℝ)/(T:ℝ)) *
        (-(reversedWienerIncrement T w ⟨T, mem_Iic.mpr le_rfl⟩)) =
      -(reversedWienerIncrement T w r - ((r.val : ℝ)/(T:ℝ)) *
        reversedWienerIncrement T w ⟨T, mem_Iic.mpr le_rfl⟩) := by ring
    _ = _ := by
      have h := centered_reversedWienerIncrement_apply T hT w hw r
      change reversedWienerIncrement T w r - ((r.val : ℝ)/(T:ℝ)) *
        reversedWienerIncrement T w ⟨T, mem_Iic.mpr le_rfl⟩ =
          -wienerCompactBridge T w ⟨T-r.val, mem_Iic.mpr tsub_le_self⟩ at h
      rw [h, neg_neg]

/-- The residual made from the positive backward increments has the
joint law of the original three compact Wiener bridge residuals. -/
theorem original_centered_reversedWienerCoordinates_law (T : ℝ≥0) :
    radialWienerCoordinatesLaw.map
      (fun B i => centerCompactWienerPath T (reversedWienerIncrement T (B i))) =
      radialWienerCoordinatesLaw.map (wienerVectorBridge T) := by
  let center (v : VectorBridgeCoordinates T) (i : Fin 3) := centerCompactWienerPath T (v i)
  have hC : Measurable center := measurable_pi_iff.mpr fun i =>
    (measurable_centerCompactWienerPath T).comp (measurable_pi_apply i)
  have hA : Measurable (fun (B : RadialWienerCoordinates) i => reversedWienerIncrement T (B i)) :=
    measurable_pi_iff.mpr fun i =>
      (measurable_reversedWienerIncrement T).comp (measurable_pi_apply i)
  have hB : Measurable (fun (B : RadialWienerCoordinates) i => wienerPast T (B i)) :=
    measurable_pi_iff.mpr fun i => (measurable_wienerPast T).comp (measurable_pi_apply i)
  change radialWienerCoordinatesLaw.map
    (center ∘ (fun B i => reversedWienerIncrement T (B i))) =
      radialWienerCoordinatesLaw.map (center ∘ (fun B i => wienerPast T (B i)))
  rw [← Measure.map_map hC hA, original_reversedWienerCoordinates_law T,
    Measure.map_map hC hB]

/-- Reflect physical observation time in the same compact interval. -/
def reverseWienerCompactResidual (T : ℝ≥0) (g : C(Iic T, ℝ)) : C(Iic T, ℝ) :=
  ⟨fun r => g ⟨T-r.val, mem_Iic.mpr tsub_le_self⟩, by
    exact g.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩

theorem measurable_reverseWienerCompactResidual (T : ℝ≥0) :
    Measurable (reverseWienerCompactResidual T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  exact ContinuousMap.measurable_iff_eval.mpr fun r =>
    ContinuousMap.measurable_eval (⟨T-r.val, mem_Iic.mpr tsub_le_self⟩ : Iic T)

/-- The whole original centered scalar residual is invariant under
reflection of its original physical time. -/
theorem original_wienerCompactResidual_reversal_law (T : ℝ≥0) (hT : 0 < T) :
    (W.map (wienerCompactBridge T)).map (reverseWienerCompactResidual T) =
      W.map (wienerCompactBridge T) := by
  let H := centerCompactWienerPath T
  have hH : Measurable H := measurable_centerCompactWienerPath T
  have hMap : W.map (H ∘ wienerReverseTail T) = W.map (wienerCompactBridge T) := by
    change W.map (H ∘ wienerReverseTail T) = W.map (H ∘ wienerPast T)
    rw [← Measure.map_map hH (measurable_wienerReverseTail T), original_wienerReverseTail_law T,
      Measure.map_map hH (measurable_wienerPast T)]
  rw [Measure.map_map (measurable_reverseWienerCompactResidual T) (measurable_wienerCompactBridge T)]
  refine (Measure.map_congr ?_).trans hMap
  have h0 := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [h0] with w hw
  apply ContinuousMap.ext
  intro r
  exact (centered_wienerReverseTail_apply T hT w hw r).symm

/-- All three original bridge residuals can be reflected simultaneously
without changing their joint compact path law. -/
theorem original_wienerVectorResidual_reversal_law (T : ℝ≥0) (hT : 0 < T) :
    (radialWienerCoordinatesLaw.map (wienerVectorBridge T)).map
      (fun (g : VectorBridgeCoordinates T) i => reverseWienerCompactResidual T (g i)) =
      radialWienerCoordinatesLaw.map (wienerVectorBridge T) := by
  let R := reverseWienerCompactResidual T
  let B := wienerCompactBridge T
  let F (v : VectorBridgeCoordinates T) (i : Fin 3) := R (v i)
  have hR : Measurable R := measurable_reverseWienerCompactResidual T
  have hB : Measurable B := measurable_wienerCompactBridge T
  have hF : Measurable F := measurable_pi_iff.mpr fun i => hR.comp (measurable_pi_apply i)
  have hOne : W.map (R ∘ B) = W.map B := by
    rw [← Measure.map_map hR hB]
    exact original_wienerCompactResidual_reversal_law T hT
  change (radialWienerCoordinatesLaw.map (wienerVectorBridge T)).map F = _
  rw [Measure.map_map hF (measurable_wienerVectorBridge T)]
  change (Measure.pi fun _ : Fin 3 => W).map (fun w i => (R ∘ B) (w i)) =
    (Measure.pi fun _ : Fin 3 => W).map (fun w i => B (w i))
  rw [Measure.pi_map_pi (f := fun _ : Fin 3 => R ∘ B)
    (fun _ => (hR.comp hB).aemeasurable),
    Measure.pi_map_pi (f := fun _ : Fin 3 => B) (fun _ => hB.aemeasurable)]
  simp only [hOne]

/-- Reflect the compact residual times and change the sign of all three
original coordinates. This is the residual convention for `B(T)-B(T-r)`. -/
def negReverseVectorResidual (T : ℝ≥0)
    (g : VectorBridgeCoordinates T) : VectorBridgeCoordinates T :=
  fun i => -reverseWienerCompactResidual T (g i)

@[simp] theorem negReverseVectorResidual_apply (T : ℝ≥0)
    (g : VectorBridgeCoordinates T) (i : Fin 3) (r : Iic T) :
    negReverseVectorResidual T g i r = -g i ⟨T-r.val, mem_Iic.mpr tsub_le_self⟩ := by
  rfl

theorem measurable_negReverseVectorResidual (T : ℝ≥0) :
    Measurable (negReverseVectorResidual T) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_neg_compactWienerPath T).comp
      ((measurable_reverseWienerCompactResidual T).comp (measurable_pi_apply i))

/-- The residual of the positive reversed increments preserves the original
joint law when written as sign change combined with time reversal. -/
theorem original_wienerVectorResidual_negReverse_law (T : ℝ≥0) (hT : 0 < T) :
    (radialWienerCoordinatesLaw.map (wienerVectorBridge T)).map (negReverseVectorResidual T) =
      radialWienerCoordinatesLaw.map (wienerVectorBridge T) := by
  let P := radialWienerCoordinatesLaw
  have h0 : ∀ᵐ B : RadialWienerCoordinates ∂P, ∀ i, B i 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    have h := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
    change ∀ᵐ w : WienerPath ∂W, w 0 = 0 at h
    have hE : MeasurePreserving (Function.eval i : RadialWienerCoordinates → WienerPath) P W :=
      measurePreserving_eval (μ := fun _ : Fin 3 => W) i
    rw [← hE.map_eq] at h
    exact ae_of_ae_map hE.measurable.aemeasurable h
  rw [Measure.map_map (measurable_negReverseVectorResidual T) (measurable_wienerVectorBridge T)]
  refine (Measure.map_congr ?_).trans (original_centered_reversedWienerCoordinates_law T)
  filter_upwards [h0] with B hB
  funext i
  apply ContinuousMap.ext
  intro r
  change -wienerCompactBridge T (B i) ⟨T-r.val, mem_Iic.mpr tsub_le_self⟩ =
    centerCompactWienerPath T (reversedWienerIncrement T (B i)) r
  exact (centered_reversedWienerIncrement_apply T hT (B i) (hB i) r).symm

end WP.Probability.Wiener

import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredTangentTimeWindows
import Papers.WP.Proof.Geometry.MeasuredScaling.ScaleProper

/-! The distance identity on the original coding windows in Curien–Le Gall,
Proposition 4 and Lemmas 5–6, constructs the full rooted measured ball
isometry in (Y.14). It suffices to supply the independently classical
coding-window event and its source law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian

open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

/-- The two translations used to identify finite excursion times with
two-sided plane times on the matched windows. -/
def tangentTime (T a t : ℝ) : ℝ := if t ≤ a then t else t - T

private theorem tangentTime_first {T a t : ℝ} (ht : t ∈ Icc 0 a) :
    tangentTime T a t = t :=
  ite_eq_left ht.2

private theorem tangentTime_last {T a b t : ℝ} (hab : a < b) (ht : t ∈ Icc b T) :
    tangentTime T a t = t-T :=
  ite_eq_right (not_le_of_gt (hab.trans_le ht.1))

/-- The coding-window membership and pairwise distance identities construct
the rooted isometry. Distance agreement is used only for points in the
ball, as in Lemma 6. Both support statements account for every preimage. -/
theorem measured_tangent_rooted_balls_of_code_distances
    (X Y : PointedMeasured) (r : ℝ≥0)
    (p : ℝ → X) (q : ℝ → Y) (hp : Measurable p) (hq : Measurable q)
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (hVolX : X.measure = ((volume : Measure ℝ).restrict (Icc 0 T)).map p)
    (hVolY : Y.measure = (volume : Measure ℝ).map q)
    (hRootX : p 0 = X.root) (hRootY : q 0 = Y.root)
    (hSurjX : ∀ x : X, ∃ t ∈ Icc 0 T, p t = x)
    (hSurjY : Function.Surjective q)
    (hFinSupport : ∀ t ∈ Icc 0 T, p t ∈ Metric.closedBall X.root (r:ℝ) → t ∈ Icc 0 a ∪ Icc b T)
    (hPlaneSupport : ∀ t, q t ∈ Metric.closedBall Y.root (r:ℝ) → t ∈ Icc 0 a ∪ Icc (b-T) 0)
    (hBall : ∀ t ∈ Icc 0 a ∪ Icc b T, p t ∈ Metric.closedBall X.root (r:ℝ) ↔
      q (tangentTime T a t) ∈ Metric.closedBall Y.root (r:ℝ))
    (hDist : ∀ s ∈ Icc 0 a ∪ Icc b T, ∀ t ∈ Icc 0 a ∪ Icc b T,
      p s ∈ Metric.closedBall X.root (r:ℝ) → p t ∈ Metric.closedBall X.root (r:ℝ) →
        dist (p s) (p t) = dist (q (tangentTime T a s)) (q (tangentTime T a t))) :
    RootedMeasuredIsometry (closedBallSpace X r) (closedBallSpace Y r) := by
  classical
  let BX := Metric.closedBall X.root (r:ℝ)
  let BY := Metric.closedBall Y.root (r:ℝ)
  let W := Icc 0 a ∪ Icc b T
  have hZero : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,ha⟩
  have hRootTime : tangentTime T a 0 = 0 := tangentTime_first hZero
  have hChoose (x : BX) : ∃ t ∈ W, p t = x.val := by
    obtain ⟨t,ht,hx⟩ := hSurjX x.val
    exact ⟨t,hFinSupport t ht (hx ▸ x.property),hx⟩
  let s (x : BX) : ℝ := Classical.choose (hChoose x)
  have hs (x : BX) : s x ∈ W ∧ p (s x) = x.val := Classical.choose_spec (hChoose x)
  have hX (x : BX) : p (s x) ∈ BX := (hs x).2 ▸ x.property
  let f (x : BX) : BY :=
    ⟨q (tangentTime T a (s x)), (hBall (s x) (hs x).1).mp (hX x)⟩
  have hMap (t : ℝ) (ht : t ∈ W) (hx : p t ∈ BX) :
      (f ⟨p t,hx⟩).val = q (tangentTime T a t) := by
    let x : BX := ⟨p t,hx⟩
    apply eq_of_dist_eq_zero
    change dist (q (tangentTime T a (s x))) (q (tangentTime T a t)) = 0
    rw [← hDist _ (hs x).1 _ ht (hX x) hx,(hs x).2]
    exact dist_self _
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (q (tangentTime T a (s x))) (q (tangentTime T a (s y))) = dist x.val y.val
    rw [← hDist _ (hs x).1 _ (hs y).1 (hX x) (hX y),(hs x).2,(hs y).2]
  have hS : Function.Surjective f := by
    intro y
    obtain ⟨u,hu⟩ := hSurjY y.val
    have hY : q u ∈ BY := hu ▸ y.property
    have ht : ∃ t ∈ W, tangentTime T a t = u := by
      rcases hPlaneSupport u hY with h | h
      · exact ⟨u,Or.inl h,tangentTime_first h⟩
      · have hT : u+T ∈ Icc b T := ⟨by linarith only [h.1],by linarith only [h.2]⟩
        exact ⟨u+T,Or.inr hT,(tangentTime_last hab hT).trans (by ring)⟩
    obtain ⟨t,ht,hTu⟩ := ht
    have hX := (hBall t ht).mpr (hTu ▸ hY)
    exact ⟨⟨p t,hX⟩,Subtype.ext ((hMap t ht hX).trans (hTu ▸ hu))⟩
  let e : BX ≃ᵢ BY := ⟨Equiv.ofBijective f ⟨hi.injective,hS⟩,hi⟩
  refine measured_tangent_rooted_balls_of_coding_windows X Y r p q hp hq T a b ha hab hb
    hVolX hVolY e ?_ hFinSupport hPlaneSupport ?_ ?_ ?_ ?_
  · have hx : p 0 ∈ BX := by rw [hRootX]; exact Metric.mem_closedBall_self r.property
    apply Subtype.ext
    change (f ⟨X.root,_⟩).val = Y.root
    simpa only [hRootTime,hRootY,hRootX] using hMap 0 (Or.inl hZero) hx
  · intro t ht
    simpa only [tangentTime_first (T:=T) ht] using hBall t (Or.inl ht)
  · intro t ht
    simpa only [tangentTime_last (T:=T) hab ht] using hBall t (Or.inr ht)
  · intro t ht hx
    exact (hMap t (Or.inl ht) hx).trans (congrArg q (tangentTime_first ht))
  · intro t ht hx
    exact (hMap t (Or.inr ht) hx).trans (congrArg q (tangentTime_last hab ht))

/-- In (Y.14) the compact unit-duration code is read at physical time
`t/Λ⁴`. The metric and volume scales are exactly `Λ` and `Λ⁴`. -/
theorem measured_tangent_rooted_balls_at_original_scale
    (X Y : ProperPointedMeasured) (r : ℝ≥0) (Λ : ℝ≥0) (hΛ : 0 < (Λ:ℝ))
    (p : ℝ → X) (q : ℝ → Y) (hp : Measurable p) (hq : Measurable q)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ (Λ:ℝ)^4)
    (hVolX : X.measure = ((volume : Measure ℝ).restrict (Icc 0 1)).map p)
    (hVolY : Y.measure = (volume : Measure ℝ).map q)
    (hRootX : p 0 = X.root) (hRootY : q 0 = Y.root)
    (hSurjX : ∀ x : X, ∃ t ∈ Icc 0 1, p t = x)
    (hSurjY : Function.Surjective q)
    (hFinSupport : ∀ t ∈ Icc 0 ((Λ:ℝ)^4),
      p (t/(Λ:ℝ)^4) ∈ Metric.closedBall X.root ((r:ℝ)/(Λ:ℝ)) →
        t ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4))
    (hPlaneSupport : ∀ t, q t ∈ Metric.closedBall Y.root (r:ℝ) →
      t ∈ Icc 0 a ∪ Icc (b-(Λ:ℝ)^4) 0)
    (hBall : ∀ t ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4),
      p (t/(Λ:ℝ)^4) ∈ Metric.closedBall X.root ((r:ℝ)/(Λ:ℝ)) ↔
        q (tangentTime ((Λ:ℝ)^4) a t) ∈ Metric.closedBall Y.root (r:ℝ))
    (hDist : ∀ s ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4), ∀ t ∈ Icc 0 a ∪ Icc b ((Λ:ℝ)^4),
      p (s/(Λ:ℝ)^4) ∈ Metric.closedBall X.root ((r:ℝ)/(Λ:ℝ)) →
      p (t/(Λ:ℝ)^4) ∈ Metric.closedBall X.root ((r:ℝ)/(Λ:ℝ)) →
        (Λ:ℝ)*dist (p (s/(Λ:ℝ)^4)) (p (t/(Λ:ℝ)^4)) =
          dist (q (tangentTime ((Λ:ℝ)^4) a s)) (q (tangentTime ((Λ:ℝ)^4) a t))) :
    RootedMeasuredIsometry
      (closedBallSpace (scaleProper Λ hΛ (Λ^4) X).toPointedMeasured r)
      (closedBallSpace Y.toPointedMeasured r) := by
  let T := (Λ:ℝ)^4
  have hT : 0 < T := pow_pos hΛ 4
  let X' := scaleProper Λ hΛ (Λ^4) X
  let p' (t : ℝ) : X' := p (t/T)
  have hp' : Measurable p' := hp.comp (measurable_id.div_const T)
  have hBL (t : ℝ) : p' t ∈ Metric.closedBall X'.root (r:ℝ) ↔
      p (t/T) ∈ Metric.closedBall X.root ((r:ℝ)/(Λ:ℝ)) := by
    exact Iff.of_eq (congrArg (fun S => p' t ∈ S) (scaleProper_closedBall Λ hΛ (Λ^4) X X.root r))
  refine measured_tangent_rooted_balls_of_code_distances X'.toPointedMeasured Y.toPointedMeasured
    r p' q hp' hq T a b ha hab hb ?_ hVolY ?_ hRootY ?_ hSurjY
    (fun t ht h => hFinSupport t ht ((hBL t).mp h)) hPlaneSupport
    (fun t ht => (hBL t).trans (hBall t ht))
    (fun s hs t ht hxs hxt => hDist s hs t ht ((hBL s).mp hxs) ((hBL t).mp hxt))
  · have he : ENNReal.ofReal T = ((Λ^4:ℝ≥0):ℝ≥0∞) := by
      have hTpow : T = ((Λ^4:ℝ≥0):ℝ) := by simp only [T,NNReal.coe_pow]
      rw [hTpow,ENNReal.ofReal_coe_nnreal]
    rw [coded_duration_measure p hp T hT,he,scaleProper_measure,hVolX]
  · change p (0/T) = X.root
    rwa [zero_div]
  · intro x
    obtain ⟨t,ht,hx⟩ := hSurjX x
    have htT : t*T ∈ Icc 0 T := ⟨mul_nonneg ht.1 hT.le,
      (mul_le_mul_of_nonneg_right ht.2 hT.le).trans_eq (one_mul _)⟩
    refine ⟨t*T,htT,?_⟩
    simpa only [p',mul_div_cancel_right₀ _ hT.ne'] using hx

end WP.V5.Brownian

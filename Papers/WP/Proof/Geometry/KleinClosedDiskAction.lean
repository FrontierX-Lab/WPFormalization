import Papers.WP.Proof.Geometry.KleinConvexHull

noncomputable section
open scoped UpperHalfPlane
open Set Metric Matrix

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The original fractional-affine Klein denominator stays strictly positive on the whole
Euclidean closed disk, including every ideal point.  Both GL determinant signs are allowed. -/
theorem kleinActionDenom_pos_closed (g : GL (Fin 2) ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    0 < kleinActionDenom g w := by
  let A := g 0 0 ^ 2 + g 1 0 ^ 2 + g 0 1 ^ 2 + g 1 1 ^ 2
  let B := 2 * (g 0 0 * g 0 1 + g 1 0 * g 1 1)
  let C := g 0 0 ^ 2 + g 1 0 ^ 2 - (g 0 1 ^ 2 + g 1 1 ^ 2)
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using g.det_ne_zero
  have hi : A ^ 2 - B ^ 2 - C ^ 2 = 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 := by
    dsimp only [A, B, C]
    ring
  have hdet : 0 < (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 := sq_pos_of_ne_zero hd
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hA : 0 < A := by nlinarith [sq_nonneg B, sq_nonneg C]
  have hwSq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have hh := (sq_le_sq₀ (norm_nonneg w) (by norm_num : (0 : ℝ) ≤ 1)).mpr hw
    rw [Complex.sq_norm, Complex.normSq_apply] at hh
    norm_num only [one_pow] at hh
    simpa only [pow_two] using hh
  have hcs : (B * w.re + C * w.im) ^ 2 ≤ (B ^ 2 + C ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
    nlinarith [sq_nonneg (B * w.im - C * w.re)]
  have hmul := mul_le_mul_of_nonneg_left hwSq (by positivity : 0 ≤ B ^ 2 + C ^ 2)
  have hdot : (B * w.re + C * w.im) ^ 2 < A ^ 2 := by nlinarith
  have he : kleinActionDenom g w = A + B * w.re + C * w.im := by
    dsimp only [kleinActionDenom, A, B, C]
    ring
  rw [he]
  nlinarith

/-- Actual continuity of the original rational formula on the full closed disk. -/
theorem continuousOn_kleinAction_closedDisk (g : GL (Fin 2) ℝ) :
    ContinuousOn (kleinAction g) (closedBall (0 : ℂ) 1) := by
  intro w hw
  have hne : kleinActionDenom g w ≠ 0 :=
    (kleinActionDenom_pos_closed g w (by simpa only [mem_closedBall, dist_zero_right] using hw)).ne'
  change ContinuousWithinAt (fun z => (kleinActionDenom g z)⁻¹ • kleinActionNumer g z) _ _
  apply ContinuousAt.continuousWithinAt
  have hD : Continuous (kleinActionDenom g) := by unfold kleinActionDenom; fun_prop
  have hN : Continuous (kleinActionNumer g) := by
    have hc : Continuous (fun z : ℂ =>
        (((kleinActionNumer g z).re : ℝ) : ℂ) +
          (((kleinActionNumer g z).im : ℝ) : ℂ) * Complex.I) := by
      dsimp only [kleinActionNumer]
      fun_prop
    convert hc using 1
    funext z
    exact (Complex.re_add_im (kleinActionNumer g z)).symm
  exact (hD.continuousAt.inv₀ hne).smul hN.continuousAt

/-- The rational action maps the full Euclidean closed disk to itself, including infinity's
Klein point and every finite ideal boundary point. -/
theorem kleinAction_maps_closedDisk (g : GL (Fin 2) ℝ) :
    MapsTo (kleinAction g) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  have hc : closure (ball (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := closure_ball 0 (by norm_num)
  have hcont : ContinuousOn (kleinAction g) (closure (ball (0 : ℂ) 1)) :=
    hc.symm ▸ continuousOn_kleinAction_closedDisk g
  have hcl : closure (kleinAction g '' ball (0 : ℂ) 1) ⊆ closedBall (0 : ℂ) 1 := by
    apply closure_minimal ?_ isClosed_closedBall
    rintro w ⟨z, hz, rfl⟩
    exact ball_subset_closedBall (kleinAction_mem_ball g hz)
  intro w hw
  apply hcl
  apply hcont.image_closure
  exact ⟨w, hc.symm ▸ hw, rfl⟩

theorem kleinAction_inv_closedDisk (g : GL (Fin 2) ℝ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : kleinAction g⁻¹ (kleinAction g w) = w := by
  have he : EqOn (fun z => kleinAction g⁻¹ (kleinAction g z)) id (ball (0 : ℂ) 1) :=
    fun z hz => kleinAction_inv g hz
  have hcont : ContinuousOn (fun z => kleinAction g⁻¹ (kleinAction g z)) (closedBall (0 : ℂ) 1) :=
    (continuousOn_kleinAction_closedDisk g⁻¹).comp'
      (continuousOn_kleinAction_closedDisk g) (kleinAction_maps_closedDisk g)
  apply he.of_subset_closure hcont continuousOn_id ball_subset_closedBall ?_ hw
  rw [closure_ball 0 (by norm_num : (1 : ℝ) ≠ 0)]

theorem kleinAction_injOn_closedDisk (g : GL (Fin 2) ℝ) :
    Set.InjOn (kleinAction g) (closedBall (0 : ℂ) 1) := by
  intro x hx y hy he
  have hh := congrArg (kleinAction g⁻¹) he
  rwa [kleinAction_inv_closedDisk g hx, kleinAction_inv_closedDisk g hy] at hh

/-- Actual closure transport inside the closed disk.  No global continuity across possible
rational poles outside that disk is asserted. -/
theorem kleinAction_image_closure (g : GL (Fin 2) ℝ) (s : Set ℂ)
    (hs : s ⊆ closedBall (0 : ℂ) 1) :
    kleinAction g '' closure s = closure (kleinAction g '' s) := by
  have hcl : closure s ⊆ closedBall (0 : ℂ) 1 := closure_minimal hs isClosed_closedBall
  have hcont := (continuousOn_kleinAction_closedDisk g).mono hcl
  have hcompact : IsCompact (closure s) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hcl
  apply Set.Subset.antisymm hcont.image_closure
  exact closure_minimal (image_mono subset_closure) (hcompact.image_of_continuousOn hcont).isClosed

/-- The full actual closed-disk Klein action as a homeomorphism, with its original rational
formula and the inverse original group element. -/
def kleinClosedDiskHomeomorph (g : GL (Fin 2) ℝ) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun w := ⟨kleinAction g w, kleinAction_maps_closedDisk g w.2⟩
  invFun w := ⟨kleinAction g⁻¹ w, kleinAction_maps_closedDisk g⁻¹ w.2⟩
  left_inv w := Subtype.ext (kleinAction_inv_closedDisk g w.2)
  right_inv w := Subtype.ext (by simpa only [inv_inv] using kleinAction_inv_closedDisk g⁻¹ w.2)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_kleinAction_closedDisk g)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_kleinAction_closedDisk g⁻¹)).subtype_mk _

end WP.Geometry.HyperbolicGaussBonnet

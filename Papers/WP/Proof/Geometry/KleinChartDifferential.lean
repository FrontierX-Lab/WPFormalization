import Papers.WP.Proof.Geometry.ActualIncidentCornerGerms
import Papers.WP.Proof.Geometry.ClosedDiskSLTangentTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Filter
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The genuine real Frechet derivative of the original rational Klein action. -/
def kleinChartDerivative (g : GL (Fin 2) ℝ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (kleinAction g) x

theorem hasFDerivAt_kleinAction (g : GL (Fin 2) ℝ) (x : ℂ)
    (hx : kleinActionDenom g x ≠ 0) : HasFDerivAt (kleinAction g) (kleinChartDerivative g x) x := by
  have hD : Differentiable ℝ (kleinActionDenom g) := by unfold kleinActionDenom; fun_prop
  have hN : Differentiable ℝ (kleinActionNumer g) := by
    have hh : Differentiable ℝ (fun w : ℂ =>
        (((kleinActionNumer g w).re : ℝ) : ℂ) +
          (((kleinActionNumer g w).im : ℝ) : ℂ) * Complex.I) := by
      dsimp only [kleinActionNumer]
      fun_prop
    convert hh using 1
    funext w
    exact (Complex.re_add_im (kleinActionNumer g w)).symm
  exact (((hD x).inv hx).smul (hN x)).hasFDerivAt

/-- The accepted actual affine-chord derivative identifies the true Frechet derivative
on every chord to a finite or ideal closed-disk endpoint. -/
theorem kleinChartDerivative_chord (g : GL (Fin 2) ℝ) (x y : ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    kleinChartDerivative g x (y - x) = (kleinActionDenom g y / kleinActionDenom g x) •
      (kleinAction g y - kleinAction g x) := by
  let f : ℝ → ℂ := fun t => (1 - t) • x + t • y
  have hf : HasDerivAt f (y - x) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const y) using 1
    · rfl
    · simp only [one_smul, neg_smul, sub_eq_add_neg, add_comm]
  have hf0 : f 0 = x := by simp [f]
  have hF : HasFDerivAt (kleinAction g) (kleinChartDerivative g x) (f 0) := by
    rw [hf0]
    exact hasFDerivAt_kleinAction g x (kleinActionDenom_pos_closed g x hx).ne'
  have hc := hF.comp_hasDerivAt 0 hf
  have ho := closedDisk_hasDerivAt_fractional_chord (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) x y
    (kleinActionDenom_pos_closed g x hx).ne' (kleinActionDenom_pos_closed g y hy).ne'
  exact hc.unique ho

theorem kleinAction_chord_exact (g : GL (Fin 2) ℝ) (x y : ℂ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    kleinAction g y - kleinAction g x = (kleinActionDenom g x / kleinActionDenom g y) •
      kleinChartDerivative g x (y - x) := by
  rw [kleinChartDerivative_chord g x y hx hy, smul_smul]
  have hr : kleinActionDenom g x / kleinActionDenom g y *
      (kleinActionDenom g y / kleinActionDenom g x) = 1 := by
    have hX := (kleinActionDenom_pos_closed g x hx).ne'
    have hY := (kleinActionDenom_pos_closed g y hy).ne'
    field_simp
  rw [hr, one_smul]

/-- The original inverse action gives the actual inverse differential at every finite point. -/
theorem kleinChartDerivative_inverse_comp (g : GL (Fin 2) ℝ) (x : ℂ) (hx : ‖x‖ < 1) :
    (kleinChartDerivative g⁻¹ (kleinAction g x)).comp (kleinChartDerivative g x) =
      ContinuousLinearMap.id ℝ ℂ := by
  have hm : kleinAction g x ∈ ball (0 : ℂ) 1 := kleinAction_mem_ball g (by simpa using hx)
  have hmx : ‖kleinAction g x‖ < 1 := by simpa using hm
  have hc := (hasFDerivAt_kleinAction g⁻¹ (kleinAction g x)
    (kleinActionDenom_pos_closed g⁻¹ _ hmx.le).ne').comp x
      (hasFDerivAt_kleinAction g x (kleinActionDenom_pos_closed g x hx.le).ne')
  have he : (fun y => kleinAction g⁻¹ (kleinAction g y)) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_ball.mem_nhds (by simpa using hx : x ∈ ball (0 : ℂ) 1)] with y hy
    exact kleinAction_inv_closedDisk g (ball_subset_closedBall hy)
  exact (hc.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)

def kleinChartTangentEquiv (g : GL (Fin 2) ℝ) (x : ℂ) (hx : ‖x‖ < 1) : ℂ ≃L[ℝ] ℂ := by
  have hleft : Function.LeftInverse (kleinChartDerivative g⁻¹ (kleinAction g x))
      (kleinChartDerivative g x) := by
    intro v
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (kleinChartDerivative_inverse_comp g x hx)
  have hmx : ‖kleinAction g x‖ < 1 := by
    have hh := kleinAction_mem_ball g (by simpa using hx)
    simpa using hh
  have hright : Function.RightInverse (kleinChartDerivative g⁻¹ (kleinAction g x))
      (kleinChartDerivative g x) := by
    intro v
    have hh := congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
      (kleinChartDerivative_inverse_comp g⁻¹ (kleinAction g x) hmx)
    change kleinChartDerivative g⁻¹⁻¹ (kleinAction g⁻¹ (kleinAction g x))
      (kleinChartDerivative g⁻¹ (kleinAction g x) v) = v at hh
    simpa only [inv_inv, kleinAction_inv_closedDisk g (by simpa using hx.le)] using hh
  exact ContinuousLinearEquiv.equivOfInverse (kleinChartDerivative g x)
    (kleinChartDerivative g⁻¹ (kleinAction g x)) hleft hright

theorem kleinChartDerivative_injective (g : GL (Fin 2) ℝ) (x : ℂ) (hx : ‖x‖ < 1) :
    Function.Injective (kleinChartDerivative g x) := (kleinChartTangentEquiv g x hx).injective

/-- Two arbitrary directions admit genuine small positive chords in the actual open disk. -/
theorem exists_small_positive_chords (x a b : ℂ) (hx : ‖x‖ < 1) :
    ∃ t : ℝ, 0 < t ∧ ‖x + t • a‖ < 1 ∧ ‖x + t • b‖ < 1 := by
  let U : Set ℝ := {t | ‖x + t • a‖ < 1 ∧ ‖x + t • b‖ < 1}
  have hc (v : ℂ) : Continuous (fun t : ℝ => ‖x + t • v‖) := by fun_prop
  have hU : IsOpen U := (isOpen_lt (hc a) continuous_const).inter
    (isOpen_lt (hc b) continuous_const)
  have hz : (0 : ℝ) ∈ U := by
    change ‖x + (0 : ℝ) • a‖ < 1 ∧ ‖x + (0 : ℝ) • b‖ < 1
    simpa only [zero_smul, add_zero] using And.intro hx hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have ht : 0 < r / 2 := by positivity
  have hm : r / 2 ∈ U := hball (by
    simp only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    linarith)
  exact ⟨r / 2, ht, hm⟩

/-- The true SL real differential preserves the actual complex-plane orientation.
It follows from real finite chords and the original determinant identity. -/
theorem slKleinChartDerivative_cross_pos (S : SL(2, ℝ)) (x : ℂ) (hx : ‖x‖ < 1)
    (a b : ℂ) (hab : 0 < cross a b) :
    0 < cross (kleinChartDerivative (Matrix.SpecialLinearGroup.mapGL ℝ S) x a)
      (kleinChartDerivative (Matrix.SpecialLinearGroup.mapGL ℝ S) x b) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  obtain ⟨t, ht, hy, hz⟩ := exists_small_positive_chords x a b hx
  let y := x + t • a
  let z := x + t • b
  have hey : y - x = t • a := by dsimp only [y]; abel
  have hez : z - x = t • b := by dsimp only [z]; abel
  have hinput : 0 < orient x y z := by
    change 0 < cross (y - x) (z - x)
    rw [hey, hez, EuclideanConvexFan.cross_smul_left, EuclideanConvexFan.cross_smul_right]
    exact mul_pos ht (mul_pos ht hab)
  have hd : g.val.det = 1 := by simp [g]
  have htrans : 0 < orient (kleinAction g x) (kleinAction g y) (kleinAction g z) := by
    apply (kleinAction_orient_sign_closed g x y z hx.le hy.le hz.le).1.mpr
    simpa only [hd, one_pow, one_mul] using hinput
  have hcd : 0 < cross (kleinChartDerivative g x (y - x))
      (kleinChartDerivative g x (z - x)) := by
    rw [kleinChartDerivative_chord g x y hx.le hy.le,
      kleinChartDerivative_chord g x z hx.le hz.le,
      EuclideanConvexFan.cross_smul_left, EuclideanConvexFan.cross_smul_right]
    exact mul_pos (div_pos (kleinActionDenom_pos_closed g y hy.le)
      (kleinActionDenom_pos_closed g x hx.le))
      (mul_pos (div_pos (kleinActionDenom_pos_closed g z hz.le)
        (kleinActionDenom_pos_closed g x hx.le)) htrans)
  rw [hey, hez, map_smul, map_smul, EuclideanConvexFan.cross_smul_left,
    EuclideanConvexFan.cross_smul_right] at hcd
  exact (mul_pos_iff_of_pos_left ht).mp ((mul_pos_iff_of_pos_left ht).mp hcd)

end WP.Geometry.HyperbolicGaussBonnet

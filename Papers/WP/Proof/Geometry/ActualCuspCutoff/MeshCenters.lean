import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshFrame
/-! Stability of circumcenters of three sites in the weighted net. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

structure Cluster (N : Net F V) (w : V → ℝ) (z : X) (t : ℝ) (i j k : V) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  ci : N.close w z t (10 ^ 11 * ε) i
  cj : N.close w z t (10 ^ 11 * ε) j
  ck : N.close w z t (10 ^ 11 * ε) k

theorem close.rad (h : N.close w z t (10 ^ 11 * ε) i) (hx : F.d x z ≤ 6) :
    F.d x (N.site i) ≤ 9 := (F.tri _ z _).trans (by linarith [h.1])

theorem close.power_error (hw : Good w) (h : N.close w z t (10 ^ 11 * ε) i)
    (hx : F.d x z ≤ 6) :
    |‖F.log x (N.site i) - F.log x z‖ ^ 2 - t| ≤ 1 / 2000 := by
  have h₁ := abs_le.mp (F.bound (by linarith : F.d x z ≤ 30)
    (by linarith [h.rad hx] : F.d x (N.site i) ≤ 30))
  have h₂ := abs_le.mp h.2
  unfold power at h₂
  rw [abs_le]
  constructor <;> linarith [(hw i).1, (hw i).2, F.small]

theorem Cluster.det_lower (hw : Good w) (h : N.Cluster w z t i j k)
    (hx : F.d x z ≤ 6) :
    1 / 1000 ≤ |det (F.log x (N.site j) - F.log x (N.site i))
      (F.log x (N.site k) - F.log x (N.site i))| := by
  have hi := h.ci.rad hx
  have hj := h.cj.rad hx
  have hk := h.ck.rad hx
  have si : F.d x (N.site i) ≤ 30 := by linarith
  have sj : F.d x (N.site j) ≤ 30 := by linarith
  have sk : F.d x (N.site k) ≤ 30 := by linarith
  have hi' := abs_le.mp (h.ci.power_error hw hx)
  refine separated_det (p := F.log x (N.site i) - F.log x z) ?_
    (F.sep si sj (N.sep _ _ h.ij)) (F.sep si sk (N.sep _ _ h.ik)) ?_ ?_ ?_ ?_ ?_
  · exact (norm_sub_le _ _).trans (show F.d x (N.site i) + F.d x z ≤ 20 by linarith)
  · rw [sub_sub_sub_cancel_right]
    exact F.sep sj sk (N.sep _ _ h.jk)
  · exact (norm_sub_le _ _).trans (show F.d x (N.site j) + F.d x (N.site i) ≤ 20 by linarith)
  · exact (norm_sub_le _ _).trans (show F.d x (N.site k) + F.d x (N.site i) ≤ 20 by linarith)
  · rw [sub_add_sub_cancel', abs_le]
    constructor <;> linarith [abs_le.mp (h.cj.power_error hw hx)]
  · rw [sub_add_sub_cancel', abs_le]
    constructor <;> linarith [abs_le.mp (h.ck.power_error hw hx)]

theorem close.projection (hi : N.close w x s (10 ^ 11 * ε) i)
    (hi' : N.close w y t (10 ^ 11 * ε) i) (hy : F.d x y ≤ 6) :
    |2 * ⟪F.log x y, F.log x (N.site i)⟫_ℝ - (s - t + F.d x y ^ 2)| ≤ 3 * (10 ^ 11 * ε) := by
  have hb := abs_le.mp (N.plane_bound w (by linarith : F.d x y ≤ 30)
    (by linarith [hi.1] : F.d x (N.site i) ≤ 30))
  unfold plane at hb
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hi.2, abs_le.mp hi'.2, F.positive]

theorem Cluster.dist (hw : Good w) (h : N.Cluster w x s i j k)
    (h' : N.Cluster w y t i j k) :
    F.d x y ≤ 120000 * (10 ^ 11 * ε) := by
  have hy : F.d x y ≤ 6 := by
    apply (F.tri _ (N.site i) _).trans
    rw [F.comm (N.site i)]
    linarith [h.ci.1, h'.ci.1]
  have hi := abs_le.mp (h.ci.projection h'.ci hy)
  refine (inner_inverse (w := F.log x y) ?_ ?_ (h.det_lower hw (x := x) (by simp))
    (η := 6 * (10 ^ 11 * ε)) ?_ ?_).trans (by linarith)
  · exact (norm_sub_le _ _).trans (show F.d x (N.site j) + F.d x (N.site i) ≤ 20 by
      linarith [h.ci.1, h.cj.1])
  · exact (norm_sub_le _ _).trans (show F.d x (N.site k) + F.d x (N.site i) ≤ 20 by
      linarith [h.ci.1, h.ck.1])
  · rw [inner_sub_right, abs_le]
    constructor <;> linarith [abs_le.mp (h.cj.projection h'.cj hy)]
  · rw [inner_sub_right, abs_le]
    constructor <;> linarith [abs_le.mp (h.ck.projection h'.ck hy)]

theorem close.variation (hi : N.close w x s (10 ^ 11 * ε) i)
    (hi' : N.close w y t (10 ^ 11 * ε) i) :
    |s - t| ≤ 6 * F.d x y + 2 * (10 ^ 11 * ε) := by
  have ht : |F.d x (N.site i) - F.d y (N.site i)| ≤ F.d x y := by
    rw [abs_le]
    constructor
    · linarith [F.tri y x (N.site i), F.comm x y]
    · linarith [F.tri x y (N.site i)]
  have he : |F.d x (N.site i) ^ 2 - F.d y (N.site i) ^ 2| ≤ 6 * F.d x y := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (F.nn _ _) (F.nn _ _))]
    exact mul_le_mul (by linarith [hi.1, hi'.1]) ht (abs_nonneg _) (by norm_num)
  have a := abs_le.mp hi.2
  have b := abs_le.mp hi'.2
  unfold power at a b
  rw [abs_le]
  constructor <;> linarith [abs_le.mp he]

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh

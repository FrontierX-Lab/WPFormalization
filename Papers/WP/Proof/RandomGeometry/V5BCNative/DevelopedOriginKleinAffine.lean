import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTriangle

/-! The continuous affine plane through the decorated ideal vertices of an original tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- The affine interpolant through the three specified Klein vertices. -/
def kleinTrianglePlane (u v w : ℂ) (a b c : ℝ) (q : ℂ) : ℝ :=
  (a*orient v w q+b*orient w u q+c*orient u v q)/orient u v w

theorem kleinTrianglePlane_eval (u v w : ℂ) (a b c : ℝ) (h : orient u v w ≠ 0) :
    kleinTrianglePlane u v w a b c u = a ∧
      kleinTrianglePlane u v w a b c v = b ∧
      kleinTrianglePlane u v w a b c w = c := by
  have h₁ : orient v w u = orient u v w := (orient_cyclic _ _ _).symm
  have h₂ : orient w u v = orient u v w := orient_cyclic w u v
  simp only [kleinTrianglePlane,orient_self_left,orient_self_right,h₁,h₂,mul_zero,
    add_zero,zero_add,mul_div_cancel_right₀ _ h,true_and]

theorem kleinTrianglePlane_combo (u v w : ℂ) (a b c : ℝ) (x y : ℂ)
    (s t : ℝ) (hst : s+t = 1) :
    kleinTrianglePlane u v w a b c (s • x+t • y) =
      s*kleinTrianglePlane u v w a b c x+t*kleinTrianglePlane u v w a b c y := by
  simp only [kleinTrianglePlane,orient_combo _ _ _ _ _ _ hst]
  simp only [div_eq_mul_inv]
  ring

theorem kleinTrianglePlane_continuous (u v w : ℂ) (a b c : ℝ) :
    Continuous (kleinTrianglePlane u v w a b c) := by
  unfold kleinTrianglePlane orient cross
  fun_prop

private theorem affine_formula_on_trianglePlane (u v w : ℂ) (a b c : ℝ)
    (q : ℂ) (h : orient u v w ≠ 0) :
    kleinTrianglePlane u v w (a+b*u.re+c*u.im) (a+b*v.re+c*v.im)
      (a+b*w.re+c*w.im) q = a+b*q.re+c*q.im := by
  rw [kleinTrianglePlane,div_eq_iff h]
  simp only [orient,cross,Complex.sub_re,Complex.sub_im]
  ring

/-- Equality of the three original inverse heights at the actual cubic center
identifies its Klein support plane with the plane of the three exact weights. -/
theorem originKleinSupportPlane_eq_trianglePlane (z : ℍ) (h : ℝ)
    (u v w : ℂ) (hArea : orient u v w ≠ 0) :
    kleinTrianglePlane u v w (originKleinSupportPlane z h u)
      (originKleinSupportPlane z h v) (originKleinSupportPlane z h w) =
      originKleinSupportPlane z h := by
  let a := (kleinDenom z/z.im)/h
  let b := -a*(klein z).re
  let c := -a*(klein z).im
  have he (q : ℂ) : originKleinSupportPlane z h q = a+b*q.re+c*q.im := by
    simp only [originKleinSupportPlane,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,a,b,c,div_eq_mul_inv]
    ring
  funext q
  rw [he u,he v,he w,he q]
  exact affine_formula_on_trianglePlane u v w a b c q hArea

/-- Equality along the actual seam and a one-sided inequality at the third
corner imply the same one-sided inequality on the whole neighboring hull. -/
theorem kleinTrianglePlane_le_on_hull (u v w x y z : ℂ)
    (a b c a' b' c' : ℝ)
    (h₀ : kleinTrianglePlane u v w a b c x ≤ kleinTrianglePlane x y z a' b' c' x)
    (h₁ : kleinTrianglePlane u v w a b c y ≤ kleinTrianglePlane x y z a' b' c' y)
    (h₂ : kleinTrianglePlane u v w a b c z ≤ kleinTrianglePlane x y z a' b' c' z) :
    ∀ q ∈ convexHull ℝ ({x,y,z}:Set ℂ),
      kleinTrianglePlane u v w a b c q ≤ kleinTrianglePlane x y z a' b' c' q := by
  apply convexHull_min
  · intro q hq
    rcases hq with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
  · intro r hr s hs d e hd he hde
    change kleinTrianglePlane u v w a b c (d • r+e • s) ≤
      kleinTrianglePlane x y z a' b' c' (d • r+e • s)
    rw [kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hde,
      kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hde]
    exact add_le_add (mul_le_mul_of_nonneg_left hr hd) (mul_le_mul_of_nonneg_left hs he)

/-- Exact projective transport of the same affine interpolant, valid on both
finite and ideal points. Each weight carries its own projective denominator. -/
theorem kleinTrianglePlane_transport (g : GL (Fin 2) ℝ)
    (u v w q : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hArea : orient u v w ≠ 0) (a b c : ℝ) :
    kleinActionDenom g q * kleinTrianglePlane (kleinAction g u) (kleinAction g v) (kleinAction g w)
      (2*a/kleinActionDenom g u) (2*b/kleinActionDenom g v) (2*c/kleinActionDenom g w)
      (kleinAction g q) = 2*kleinTrianglePlane u v w a b c q := by
  let D := kleinActionDenom g
  let G := kleinAction g
  let K := 8*g.val.det^3
  have hD (p : ℂ) (hp : ‖p‖ ≤ 1) : D p ≠ 0 :=
    (kleinActionDenom_pos_closed g p hp).ne'
  have hK : K ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hO (x y z : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      orient (G x) (G y) (G z) = K*orient x y z/(D x*D y*D z) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (hD x hx) (hD y hy)) (hD z hz)),mul_comm]
    exact kleinAction_orient_scaled g x y z (hD x hx) (hD y hy) (hD z hz)
  change D q * kleinTrianglePlane (G u) (G v) (G w)
      (2*a/D u) (2*b/D v) (2*c/D w) (G q) = _
  rw [kleinTrianglePlane,kleinTrianglePlane,hO u v w hu hv hw,hO v w q hv hw hq,
    hO w u q hw hu hq,hO u v q hu hv hq]
  field_simp [hD u hu,hD v hv,hD w hw,hD q hq,hArea,hK]


/-- An original tile plane can be reconstructed in any oriented, noncollinear
Klein frame from its values at that frame's three corners. -/
theorem kleinTrianglePlane_reconstruct (u v w x y z : ℂ) (a b c : ℝ)
    (hArea : orient u v w ≠ 0) :
    let P := kleinTrianglePlane x y z a b c
    kleinTrianglePlane u v w (P u) (P v) (P w) = P := by
  intro P
  let a₀ := P 0
  let b₀ := P 1-P 0
  let c₀ := P Complex.I-P 0
  have he (q : ℂ) : P q = a₀+b₀*q.re+c₀*q.im := by
    simp only [a₀,b₀,c₀,P,kleinTrianglePlane,orient,cross,Complex.sub_re,Complex.sub_im,
      Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      div_eq_mul_inv]
    ring
  funext q
  rw [he u,he v,he w,he q]
  exact affine_formula_on_trianglePlane u v w a₀ b₀ c₀ q hArea

/-- When two original tile planes coincide at both seam endpoints, their
difference is exactly the signed seam coordinate times one corner difference. -/
theorem kleinTrianglePlane_seam_difference (u v w : ℂ) (hArea : orient u v w ≠ 0)
    (p₀ p₁ p₂ q₀ q₁ q₂ : ℂ) (a b c a' b' c' : ℝ)
    (hu : kleinTrianglePlane p₀ p₁ p₂ a b c u = kleinTrianglePlane q₀ q₁ q₂ a' b' c' u)
    (hv : kleinTrianglePlane p₀ p₁ p₂ a b c v = kleinTrianglePlane q₀ q₁ q₂ a' b' c' v)
    (r : ℂ) :
    let P := kleinTrianglePlane p₀ p₁ p₂ a b c
    let Q := kleinTrianglePlane q₀ q₁ q₂ a' b' c'
    Q r-P r = ((Q w-P w)/orient u v w) * orient u v r := by
  intro P Q
  change P u = Q u at hu
  change P v = Q v at hv
  let s₁ := Q u
  let s₂ := Q v
  have hP := kleinTrianglePlane_reconstruct u v w p₀ p₁ p₂ a b c hArea
  have hQ := kleinTrianglePlane_reconstruct u v w q₀ q₁ q₂ a' b' c' hArea
  have hp : P r = kleinTrianglePlane u v w s₁ s₂ (P w) r := by
    have hp' := congrFun hP r
    change kleinTrianglePlane u v w (P u) (P v) (P w) r = P r at hp'
    rw [hu,hv] at hp'
    exact hp'.symm
  have hq : Q r = kleinTrianglePlane u v w s₁ s₂ (Q w) r := (congrFun hQ r).symm
  rw [hp,hq]
  simp only [kleinTrianglePlane,div_eq_mul_inv]
  ring

end WP.V5.Brownian.BC

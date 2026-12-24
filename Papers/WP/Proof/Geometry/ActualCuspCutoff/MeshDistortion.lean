import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshTriangle
/-! Uniform lower and upper distance estimates on each standard triangle. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

def refDist (p q : referenceTriangle) : ℝ :=
  ‖Complex.equivRealProdCLM.symm (p.val - q.val)‖

theorem reference_bounds (p q : referenceTriangle) :
    |referenceBarycentric p.val 1 - referenceBarycentric q.val 1| ≤ 2 * refDist p q ∧
    |referenceBarycentric p.val 2 - referenceBarycentric q.val 2| ≤ 2 * refDist p q := by
  let z := Complex.equivRealProdCLM.symm (p.val - q.val)
  have hx : |p.val.2 - q.val.2| ≤ refDist p q := Complex.abs_im_le_norm z
  have hy : |p.val.1 - q.val.1| ≤ refDist p q := Complex.abs_re_le_norm z
  have hs : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have ht : |(p.val.1 - q.val.1) / Real.sqrt 3| ≤ refDist p q := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) hs).trans hy
  rw [abs_le] at hx ht
  change |p.val.2 - p.val.1 / Real.sqrt 3 - (q.val.2 - q.val.1 / Real.sqrt 3)| ≤ _ ∧
    |2 * p.val.1 / Real.sqrt 3 - 2 * q.val.1 / Real.sqrt 3| ≤ _
  rw [sub_div] at ht
  rw [mul_div_assoc, mul_div_assoc (2 : ℝ), abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem distance_of_reference {p q : referenceTriangle} {r : ℝ}
    (h₁ : |referenceBarycentric p.val 1 - referenceBarycentric q.val 1| ≤ r)
    (h₂ : |referenceBarycentric p.val 2 - referenceBarycentric q.val 2| ≤ r) :
    refDist p q ≤ 4 * r := by
  change |p.val.2 - p.val.1 / Real.sqrt 3 - (q.val.2 - q.val.1 / Real.sqrt 3)| ≤ r at h₁
  change |2 * p.val.1 / Real.sqrt 3 - 2 * q.val.1 / Real.sqrt 3| ≤ r at h₂
  rw [mul_div_assoc, mul_div_assoc (2 : ℝ), abs_le] at h₂
  have hs : 0 < Real.sqrt 3 := by positivity
  have ht : Real.sqrt 3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hr : 0 ≤ r := (abs_nonneg _).trans h₁
  rw [abs_le] at h₁
  have hx : |p.val.2 - q.val.2| ≤ 2 * r := by
    rw [abs_le]
    constructor <;> linarith
  have hy : |p.val.1 - q.val.1| ≤ r := by
    have hc : |(p.val.1 - q.val.1) / Real.sqrt 3| ≤ r / 2 := by
      rw [sub_div, abs_le]
      constructor <;> linarith
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at hc
    nlinarith [mul_le_mul_of_nonneg_left ht hr]
  unfold refDist
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |p.val.1 - q.val.1| + |p.val.2 - q.val.2| ≤ _
  linarith


namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

variable [Fintype V] {T S : N.Face w} {a b : V → ℝ}

namespace Face

variable [CompactSpace X] [Nonempty X] (T : N.Face w)

def point (p : referenceTriangle) : X := N.minimum (faceVertexWeight T.vertex p.val)

theorem point_near (hw : Good w) (p : referenceTriangle) :
    F.d (T.point p) T.center ≤ 6 := ((T.mass p).near_minimum hw).trans (by norm_num)

theorem point_diameter (hw : Good w) (p q : referenceTriangle) :
    dist (T.point p) (T.point q) ≤ 12 * δ := by
  have h : F.d (T.point p) (T.point q) ≤ 12 := by
    linarith [F.tri (T.point p) T.center (T.point q), T.point_near hw p, T.point_near hw q,
      F.comm T.center (T.point q)]
  rw [F.eq, div_le_iff₀ F.scale] at h
  exact h

theorem point_inverse (hw : Good w) (p q : referenceTriangle) :
    refDist p q ≤ (320000 / δ) * dist (T.point p) (T.point q) := by
  have hx := T.point_near hw q
  have h := (T.mass p).coordinate_le (T.mass q) hw hx
  have hz : N.moment (faceVertexWeight T.vertex q.val) (T.point q) = 0 := (T.mass q).balance hw
  simp_rw [T.weight, hz, sub_zero] at h
  have hm : ‖N.moment (faceVertexWeight T.vertex p.val) (T.point q)‖ ≤
      4 * F.d (T.point q) (T.point p) := (T.mass p).moment_le hw hx
  apply (distance_of_reference h.1 h.2).trans
  rw [F.comm, F.eq] at hm
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

theorem point_forward (hw : Good w) (p q : referenceTriangle) :
    dist (T.point p) (T.point q) ≤ (320 * δ) * refDist p q := by
  have hx := T.point_near hw q
  have hm := (T.mass p).moment_delta (T.mass q) (T.point q)
  have hz : N.moment (faceVertexWeight T.vertex q.val) (T.point q) = 0 := (T.mass q).balance hw
  simp_rw [T.weight, hz, sub_zero] at hm
  have hd : F.d (T.point q) (T.point p) ≤
      4 * ‖N.moment (faceVertexWeight T.vertex p.val) (T.point q)‖ := (T.mass p).distance_le hw hx
  have h₁ := T.side hw hx 1 0
  have h₂ := T.side hw hx 2 0
  rw [F.comm, F.eq, div_le_iff₀ F.scale, hm] at hd
  apply hd.trans
  have hr : 0 ≤ refDist p q := norm_nonneg _
  obtain ⟨hp, hq⟩ := reference_bounds p q
  have hi (a : ℝ) (b : ℂ) (ha : |a| ≤ 2 * refDist p q) (hb : ‖b‖ ≤ 20) :
      ‖a • b‖ ≤ 40 * refDist p q := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans (by linarith)
  have he := (norm_add_le _ _).trans (add_le_add (hi _ _ hp h₁) (hi _ _ hq h₂))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 4))
    F.scale.le).trans (by linarith)

end Face

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh

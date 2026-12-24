import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Trigonometric

/-! The genuine two-diagonal Fricke exchange admits a logarithmic
boundary flux, with an edge-relative quantitative error. -/

noncomputable section
set_option autoImplicit false

/-! Multiplicative flux identities on a four-ended sphere. The first
peripheral is geodesic, and any of the other three may be a cusp. -/


namespace WP.V5.GenuineChildCut.FourBoundary

/-- The trace polynomial in the order AB, AC, BC where A is the first
peripheral and all three separating traces are negated. -/
def fricke (a b c d x y z : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + z ^ 2 - x * y * z + (a * b + c * d) * x +
    (a * c + b * d) * y + (a * d + b * c) * z +
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + a * b * c * d - 4)

def exchange (a b c d x y z : ℝ) : ℝ := x * y - a * d - b * c - z

/-- The product of the two length factors of the normalized boundary gap. -/
def lengthProduct (a b x : ℝ) : ℝ := x ^ 2 + a * b * x + b ^ 2 + a ^ 2 - 4

/-- Oriented multiplicative edge quantity, in the positive eigenvalue r
of the first peripheral. -/
def Q (r b c d x y z : ℝ) : ℝ :=
  (x + r * b) * (y + r * c) + (r - r⁻¹) * (d + r * z)

def edge (r b c d x y z : ℝ) : ℝ :=
  Real.log (Q r b c d x y z) -
    (Real.log (lengthProduct (r + r⁻¹) b x) + Real.log (lengthProduct (r + r⁻¹) c y)) / 2

theorem exchange_fricke (a b c d x y z : ℝ) :
    fricke a b c d x y (exchange a b c d x y z) = fricke a b c d x y z := by
  unfold fricke exchange
  ring

theorem fricke_rotate (a b c d x y z : ℝ) :
    fricke a c d b y z x = fricke a b c d x y z := by
  unfold fricke
  ring

theorem Q_exchange {r : ℝ} (hr : 0 < r) (b c d x y z : ℝ) :
    Q r b c d x y (exchange (r + r⁻¹) b c d x y z) = r ^ 2 * Q r⁻¹ b c d x y z := by
  unfold Q exchange
  rw [inv_inv]
  field_simp
  ring

theorem Q_difference {r : ℝ} (hr : 0 < r) (b c d x y z : ℝ) :
    Q r b c d x y z - Q r⁻¹ b c d x y z =
      (r - r⁻¹) * (b * y + c * x + (r + r⁻¹) * (b * c + z) + 2 * d) := by
  unfold Q
  rw [inv_inv]
  field_simp
  ring

theorem Q_product_defect {r : ℝ} (hr : 0 < r) (b c d x y z : ℝ) :
    Q r b c d x y z * Q r⁻¹ b c d x y z -
        lengthProduct (r + r⁻¹) b x * lengthProduct (r + r⁻¹) c y =
      -(r - r⁻¹) ^ 2 * fricke (r + r⁻¹) b c d x y z := by
  unfold Q lengthProduct fricke
  rw [inv_inv]
  field_simp
  ring

theorem Q_triangle_defect {r : ℝ} (hr : 0 < r) (b c d x y z : ℝ) :
    Q r b c d x y z * Q r c d b y z x -
        r ^ 2 * lengthProduct (r + r⁻¹) c y * Q r⁻¹ d b c z x y =
      (r - r⁻¹) * r * (y + r * c) * fricke (r + r⁻¹) b c d x y z := by
  unfold Q lengthProduct fricke
  rw [inv_inv]
  field_simp
  ring

variable {r b c d x y z : ℝ}

theorem Q_product (hr : 0 < r) (h : fricke (r + r⁻¹) b c d x y z = 0) :
    Q r b c d x y z * Q r⁻¹ b c d x y z =
      lengthProduct (r + r⁻¹) b x * lengthProduct (r + r⁻¹) c y := by
  apply sub_eq_zero.mp
  rw [Q_product_defect hr, h, mul_zero]

theorem Q_triangle (hr : 0 < r) (h : fricke (r + r⁻¹) b c d x y z = 0) :
    Q r b c d x y z * Q r c d b y z x * Q r d b c z x y =
      r ^ 2 * lengthProduct (r + r⁻¹) b x * lengthProduct (r + r⁻¹) c y *
        lengthProduct (r + r⁻¹) d z := by
  have he := Q_triangle_defect hr b c d x y z
  rw [h, mul_zero, sub_eq_zero] at he
  have h' : fricke (r + r⁻¹) d b c z x y = 0 :=
    (fricke_rotate _ _ _ _ _ _ _).trans ((fricke_rotate _ _ _ _ _ _ _).trans h)
  rw [he]
  linear_combination r ^ 2 * lengthProduct (r + r⁻¹) c y * (Q_product hr h')

theorem two_le_trace (hr : 0 < r) : 2 ≤ r + r⁻¹ := by
  apply (mul_le_mul_iff_left₀ hr).mp
  rw [add_mul, inv_mul_cancel₀ hr.ne']
  nlinarith [sq_nonneg (r - 1)]

theorem lengthProduct_pos {a : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 < x) :
    0 < lengthProduct a b x := by
  have h₀ := mul_pos (mul_pos (zero_lt_two.trans_le ha) (zero_lt_two.trans_le hb))
    (zero_lt_two.trans hx)
  unfold lengthProduct
  nlinarith

theorem Q_pos (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z) : 0 < Q r b c d x y z := by
  have hr₀ := zero_lt_one.trans hr
  have hδ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hr).trans hr)
  have hb₀ := zero_lt_two.trans_le hb
  have hc₀ := zero_lt_two.trans_le hc
  have hd₀ := zero_lt_two.trans_le hd
  have hx₀ := zero_lt_two.trans hx
  have hy₀ := zero_lt_two.trans hy
  have hz₀ := zero_lt_two.trans hz
  unfold Q
  positivity

theorem edge_eq_log_ratio (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : fricke (r + r⁻¹) b c d x y z = 0) :
    2 * edge r b c d x y z = Real.log (Q r b c d x y z) - Real.log (Q r⁻¹ b c d x y z) := by
  have hr₀ := zero_lt_one.trans hr
  have hq := Q_pos hr hb hc hd hx hy hz
  have hp := lengthProduct_pos (two_le_trace hr₀) hb hx
  have ht := lengthProduct_pos (two_le_trace hr₀) hc hy
  have he := Q_product hr₀ h
  have hn : 0 < Q r⁻¹ b c d x y z :=
    pos_of_mul_pos_right (he.symm ▸ mul_pos hp ht) hq.le
  have hl := congrArg Real.log he
  rw [Real.log_mul hq.ne' hn.ne', Real.log_mul hp.ne' ht.ne'] at hl
  unfold edge
  linarith

theorem edge_triangle (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : fricke (r + r⁻¹) b c d x y z = 0) :
    edge r b c d x y z + edge r c d b y z x + edge r d b c z x y = 2 * Real.log r := by
  have hr₀ := zero_lt_one.trans hr
  have h₁ := Q_pos hr hb hc hd hx hy hz
  have h₂ := Q_pos hr hc hd hb hy hz hx
  have h₃ := Q_pos hr hd hb hc hz hx hy
  have hp := lengthProduct_pos (two_le_trace hr₀) hb hx
  have ht := lengthProduct_pos (two_le_trace hr₀) hc hy
  have hu := lengthProduct_pos (two_le_trace hr₀) hd hz
  have hl := congrArg Real.log (Q_triangle hr₀ h)
  simp only [Real.log_mul (ne_of_gt (mul_pos h₁ h₂)) h₃.ne', Real.log_mul h₁.ne' h₂.ne',
    Real.log_mul (ne_of_gt (mul_pos (mul_pos (sq_pos_of_pos hr₀) hp) ht)) hu.ne',
    Real.log_mul (ne_of_gt (mul_pos (sq_pos_of_pos hr₀) hp)) ht.ne',
    Real.log_mul (ne_of_gt (sq_pos_of_pos hr₀)) hp.ne', Real.log_pow,
    Nat.cast_ofNat] at hl
  unfold edge
  linarith

theorem edge_complement (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : fricke (r + r⁻¹) b c d x y z = 0) :
    edge r b c d x y z + edge r b c d x y (exchange (r + r⁻¹) b c d x y z) =
      2 * Real.log r := by
  have hr₀ := zero_lt_one.trans hr
  have hp := lengthProduct_pos (two_le_trace hr₀) hb hx
  have ht := lengthProduct_pos (two_le_trace hr₀) hc hy
  have he := Q_product hr₀ h
  have hq := Q_pos hr hb hc hd hx hy hz
  have hn : 0 < Q r⁻¹ b c d x y z :=
    pos_of_mul_pos_right (he.symm ▸ mul_pos hp ht) hq.le
  have hl := congrArg Real.log he
  rw [Real.log_mul hq.ne' hn.ne', Real.log_mul hp.ne' ht.ne'] at hl
  unfold edge
  rw [Q_exchange hr₀, Real.log_mul (sq_pos_of_pos hr₀).ne' hn.ne', Real.log_pow]
  norm_num
  linarith

end WP.V5.GenuineChildCut.FourBoundary

/-! A strict outward exchange stays in the physical trace range. The
opposite of a smaller trace exceeds both retained traces by at least four. -/


namespace WP.V5.GenuineChildCut.FourBoundary

variable {a b c d x y z : ℝ}

theorem fricke_product (h : fricke a b c d x y z = 0) :
    z * exchange a b c d x y z = x ^ 2 + y ^ 2 + (a * b + c * d) * x +
      (a * c + b * d) * y + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + a * b * c * d - 4) := by
  unfold fricke at h
  unfold exchange
  linear_combination -h

theorem fricke_product_dist (h : fricke a b c d x y z = 0) :
    (z - 2) * (exchange a b c d x y z - 2) =
      (x - y) ^ 2 + (a * b + c * d) * x + (a * c + b * d) * y +
        2 * (a * d + b * c) + (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + a * b * c * d) := by
  unfold fricke at h
  unfold exchange
  linear_combination -h

theorem exchange_large (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z) (h : fricke a b c d x y z = 0) :
    2 < exchange a b c d x y z := by
  have ha₀ := zero_lt_two.trans_le ha
  have hb₀ := zero_lt_two.trans_le hb
  have hc₀ := zero_lt_two.trans_le hc
  have hd₀ := zero_lt_two.trans_le hd
  have hx₀ := zero_lt_two.trans hx
  have hy₀ := zero_lt_two.trans hy
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hz.le)
  rw [fricke_product_dist h]
  positivity

private theorem eight_le_coeff (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    8 ≤ a * b + c * d := by
  have h₁ := mul_le_mul ha hb zero_le_two (zero_le_two.trans ha)
  have h₂ := mul_le_mul hc hd zero_le_two (zero_le_two.trans hc)
  linarith

theorem exchange_growth (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z) (h : fricke a b c d x y z = 0)
    (hout : z ≤ exchange a b c d x y z) :
    max x y + 4 ≤ exchange a b c d x y z := by
  have hx₀ := zero_lt_two.trans hx
  have hy₀ := zero_lt_two.trans hy
  have hz₀ := (zero_lt_two.trans hz).trans_le hout
  have h₁ := mul_le_mul_of_nonneg_right (eight_le_coeff ha hb hc hd) hx₀.le
  have h₂ := mul_le_mul_of_nonneg_right (eight_le_coeff ha hc hb hd) hy₀.le
  have hp := mul_le_mul_of_nonneg_right hout hz₀.le
  rw [fricke_product h] at hp
  have hpos := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_two.trans ha)
    (zero_le_two.trans hb)) (zero_le_two.trans hc)) (zero_le_two.trans hd)
  have hq : 12 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + a * b * c * d - 4 := by nlinarith
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]
    nlinarith [sq_nonneg x]
  · rw [max_eq_left hyx]
    nlinarith [sq_nonneg y]

theorem exchange_outgoing_of_le (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z) (h : fricke a b c d x y z = 0)
    (hle : z ≤ max x y) : z < exchange a b c d x y z := by
  by_contra! he
  have hh := (exchange_fricke a b c d x y z).trans h
  have hi : exchange a b c d x y (exchange a b c d x y z) = z := by
    unfold exchange
    ring
  have he' := exchange_growth ha hb hc hd hx hy (exchange_large ha hb hc hd hx hy hz h) hh
    (show exchange a b c d x y z ≤ exchange a b c d x y (exchange a b c d x y z) from
      he.trans hi.symm.le)
  rw [hi] at he'
  linarith

end WP.V5.GenuineChildCut.FourBoundary

/-! Endpoint terms of a geodesic-base edge give the two half-gaps
at the genuine physical boundary length. -/


namespace WP.V5.GenuineChildCut.FourBoundary

def tr (t : ℝ) : ℝ := t + t⁻¹

def endpointProduct (r b t : ℝ) : ℝ :=
  tr t + r * b + (r ^ 2 - 1) / t

def endpoint (r b t : ℝ) : ℝ :=
  Real.log (endpointProduct r b t) - Real.log (lengthProduct (tr r) b (tr t)) / 2

theorem endpointProduct_expansion (r b t : ℝ) :
    endpointProduct r b t = t + r * b + r ^ 2 / t := by
  unfold endpointProduct tr
  ring

theorem endpoint_factorization {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (b : ℝ) :
    lengthProduct (tr r) b (tr t) =
      (b + r * t + (r * t)⁻¹) * (b + t / r + r / t) := by
  unfold lengthProduct tr
  field_simp
  ring

theorem endpointProduct_pos {r b t : ℝ} (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) :
    0 < endpointProduct r b t := by
  rw [endpointProduct_expansion]
  positivity

theorem endpoint_log_ratio {r b t : ℝ} (hr : 0 < r) (hb : 0 < b) (ht : 0 < t) :
    2 * endpoint r b t = 2 * Real.log r -
      Real.log ((b + r * t + (r * t)⁻¹) / (b + t / r + r / t)) := by
  have h₁ : 0 < b + r * t + (r * t)⁻¹ := by positivity
  have h₂ : 0 < b + t / r + r / t := by positivity
  have hp : endpointProduct r b t = r * (b + t / r + r / t) := by
    rw [endpointProduct_expansion]
    field_simp
    ring
  unfold endpoint
  rw [hp, endpoint_factorization hr ht, Real.log_mul hr.ne' h₂.ne',
    Real.log_mul h₁.ne' h₂.ne', Real.log_div h₁.ne' h₂.ne']
  ring

/-- The first peripheral length is L, the partner length is P and the
geometric separating waist has length l. -/
theorem endpoint_physical_gap (L P l : ℝ) :
    2 * endpoint (Real.exp (L / 2)) (2 * Real.cosh (P / 2)) (Real.exp (l / 2)) =
      L - Real.log ((Real.cosh (P / 2) + Real.cosh ((l + L) / 2)) /
        (Real.cosh (P / 2) + Real.cosh ((l - L) / 2))) := by
  let r := Real.exp (L / 2)
  let t := Real.exp (l / 2)
  have hr : 0 < r := Real.exp_pos _
  have ht : 0 < t := Real.exp_pos _
  have hp := Real.cosh_pos (P / 2)
  have he : Real.cosh ((l + L) / 2) = (r * t + (r * t)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, show (l + L) / 2 = l / 2 + L / 2 by ring,
      Real.exp_add, mul_comm]
  have he' : Real.cosh ((l - L) / 2) = (t / r + r / t) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, sub_div, Real.exp_sub, inv_div]
  rw [endpoint_log_ratio hr (mul_pos zero_lt_two hp) ht, he, he']
  have hlog : Real.log r = L / 2 := Real.log_exp _
  rw [hlog, show 2 * (L / 2) = L by ring]
  congr 2
  field_simp
  ring

/-- The exact change of variables for the error at the opposite edge. -/
theorem edge_minus_endpoints {r b c d t s z : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) (hs : 0 < s) :
    edge r b c d (tr t) (tr s) z - (endpoint r b t + endpoint r c s) =
      Real.log (Q r b c d (tr t) (tr s) z) -
        Real.log (endpointProduct r b t * endpointProduct r c s) := by
  rw [Real.log_mul (endpointProduct_pos hr hb ht).ne' (endpointProduct_pos hr hc hs).ne']
  unfold endpoint edge tr
  ring

theorem Q_endpoint_difference {r t s : ℝ} (hr : 0 < r) (ht : 0 < t) (hs : 0 < s)
    (b c d z : ℝ) :
    Q r b c d (tr t) (tr s) z - endpointProduct r b t * endpointProduct r c s =
      (r ^ 2 - 1) *
        (z - (t / s + s / t) + d / r - r * b / s - r * c / t - (r ^ 2 + 1) / (t * s)) := by
  unfold Q endpointProduct tr
  field_simp
  ring

end WP.V5.GenuineChildCut.FourBoundary

/-! Compare the smaller root of the four-boundary trace relation with
the smaller root of the equation for two commuting positive matrices. -/


namespace WP.V5.GenuineChildCut.FourBoundary

def remainder (a b c d x y z : ℝ) : ℝ :=
  (a * b + c * d) * x + (a * c + b * d) * y + (a * d + b * c) * z +
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + a * b * c * d)

def remCap (a b c d : ℝ) : ℝ := remainder a b c d 1 1 1

def small (t s : ℝ) : ℝ := t / s + s / t

def large (t s : ℝ) : ℝ := t * s + (t * s)⁻¹

theorem tr_product (t s : ℝ) : tr t * tr s = small t s + large t s := by
  unfold tr small large
  rw [mul_inv]
  ring

theorem tr_discriminant (t s : ℝ) :
    large t s - small t s = (t - t⁻¹) * (s - s⁻¹) := by
  unfold small large
  rw [mul_inv]
  ring

theorem small_large_product {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    small t s * large t s = tr t ^ 2 + tr s ^ 2 - 4 := by
  unfold tr small large
  field_simp
  ring

theorem fricke_small_root_difference {a b c d t s z : ℝ}
    (ht : 0 < t) (hs : 0 < s) (h : fricke a b c d (tr t) (tr s) z = 0) :
    (z - small t s) * (large t s - z) = remainder a b c d (tr t) (tr s) z := by
  unfold fricke at h
  unfold remainder
  linear_combination -h - (small_large_product ht hs) - z * (tr_product t s)

variable {a b c d t s z δ : ℝ}

theorem smaller_root_le_half (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hout : z ≤ exchange a b c d (tr t) (tr s) z) :
    2 * z ≤ tr t * tr s := by
  unfold exchange at hout
  linarith [mul_nonneg (zero_le_two.trans ha) (zero_le_two.trans hd),
    mul_nonneg (zero_le_two.trans hb) (zero_le_two.trans hc)]

theorem remainder_bounded (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 0 < z) (hxy : z ≤ x * y) :
    0 < remainder a b c d x y z ∧ remainder a b c d x y z ≤ remCap a b c d * (x * y) := by
  have ha₀ := zero_lt_two.trans_le ha
  have hb₀ := zero_lt_two.trans_le hb
  have hc₀ := zero_lt_two.trans_le hc
  have hd₀ := zero_lt_two.trans_le hd
  have hx₀ := zero_lt_two.trans_le hx
  have hy₀ := zero_lt_two.trans_le hy
  have hx' := le_mul_of_one_le_right hx₀.le (show 1 ≤ y by linarith)
  have hy' := le_mul_of_one_le_left hy₀.le (show 1 ≤ x by linarith)
  have hp : 1 ≤ x * y := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hx' (show 0 ≤ a * b + c * d by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hy' (show 0 ≤ a * c + b * d by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hxy (show 0 ≤ a * d + b * c by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + a * b * c * d by positivity)
  unfold remCap remainder
  exact ⟨by positivity, by linarith only [h₁, h₂, h₃, h₄]⟩

/-- The root estimate uses only the peripheral traces and the common
positive lower bound for both normalized discriminants. -/
theorem smaller_root_bound (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (ht : 0 < t) (hs : 0 < s) (hz : 0 < z)
    (h : fricke a b c d (tr t) (tr s) z = 0)
    (hout : z ≤ exchange a b c d (tr t) (tr s) z)
    (hδ : 0 < δ) (htδ : δ * tr t ≤ t - t⁻¹) (hsδ : δ * tr s ≤ s - s⁻¹) :
    0 < z - small t s ∧ z - small t s ≤ 2 * remCap a b c d / δ ^ 2 := by
  have hx : 2 ≤ tr t := two_le_trace ht
  have hy : 2 ≤ tr s := two_le_trace hs
  have hx₀ := zero_lt_two.trans_le hx
  have hy₀ := zero_lt_two.trans_le hy
  have hxy := smaller_root_le_half ha hb hc hd hout
  obtain ⟨hr, hr'⟩ := remainder_bounded ha hb hc hd hx hy hz
    (show z ≤ tr t * tr s by linarith)
  have hs' : δ ^ 2 * (tr t * tr s) ≤ large t s - small t s := by
    rw [tr_discriminant]
    convert mul_le_mul htδ hsδ (mul_pos hδ hy₀).le ((mul_pos hδ hx₀).le.trans htδ)
      using 1
    ring
  have hgap : δ ^ 2 * (tr t * tr s) ≤ 2 * (large t s - z) := by
    linarith only [hs', hxy, tr_product t s]
  have hpos : 0 < large t s - z := by
    linarith only [hgap, mul_pos (sq_pos_of_pos hδ) (mul_pos hx₀ hy₀)]
  have he := fricke_small_root_difference ht hs h
  have hdiff := pos_of_mul_pos_left (he.trans_gt hr) hpos.le
  refine ⟨hdiff, ?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos hδ)]
  apply (mul_le_mul_iff_left₀ (mul_pos hx₀ hy₀)).mp
  have hm := mul_le_mul_of_nonneg_left hgap hdiff.le
  linarith only [hm, he, hr']

end WP.V5.GenuineChildCut.FourBoundary

/-! The logarithmic flux approximates the two endpoint terms with a
uniform error measured against the flux itself. -/


namespace WP.V5.GenuineChildCut.FourBoundary

private theorem log_lipschitz_on_tail {m A B : ℝ} (hm : 0 < m) (ha : m ≤ A) (hb : m ≤ B) :
    |Real.log A - Real.log B| ≤ |A - B| / m := by
  have hu {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hm' : m ≤ y) :
      Real.log x - Real.log y ≤ |x - y| / m := by
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    calc
      _ = (x - y) / y := by rw [sub_div, div_self hy.ne']
      _ ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy.le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hm hm'
  have hA := hm.trans_le ha
  have hB := hm.trans_le hb
  have h := hu hB hA ha
  rw [abs_sub_comm B] at h
  exact abs_le.mpr ⟨by linarith, hu hA hB hb⟩

private theorem log_lower {w a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 2 * w = Real.log a - Real.log b) : a - b ≤ 2 * w * a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  apply (div_le_iff₀ ha).mp
  rw [sub_div, div_self ha.ne']
  linarith

/-- A constant controlled only by the four fixed boundary traces. -/
def edgeCap (r b c d : ℝ) : ℝ :=
  (1 + r * b) * (1 + r * c) + (r - r⁻¹) * (d + r)

variable {r b c d x y z : ℝ}

theorem Q_bounds (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (hout : z ≤ exchange (tr r) b c d x y z) :
    x * y ≤ Q r b c d x y z ∧ Q r b c d x y z ≤ edgeCap r b c d * (x * y) := by
  have hr₀ := zero_lt_one.trans hr
  have hb₀ := zero_lt_two.trans_le hb
  have hc₀ := zero_lt_two.trans_le hc
  have hd₀ := zero_lt_two.trans_le hd
  have hx₀ := zero_lt_two.trans hx
  have hy₀ := zero_lt_two.trans hy
  have hz₀ := zero_lt_two.trans hz
  have hδ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hr).trans hr)
  have hxy : 1 ≤ x * y :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hzp : z ≤ x * y := by
    have ha : 0 < tr r := zero_lt_two.trans_le (two_le_trace hr₀)
    unfold exchange at hout
    linarith [mul_pos ha hd₀, mul_pos hb₀ hc₀]
  have hpb : x + r * b ≤ (1 + r * b) * x := by
    linarith [le_mul_of_one_le_right (mul_pos hr₀ hb₀).le (show 1 ≤ x by linarith)]
  have hpc : y + r * c ≤ (1 + r * c) * y := by
    linarith [le_mul_of_one_le_right (mul_pos hr₀ hc₀).le (show 1 ≤ y by linarith)]
  have hpd : d + r * z ≤ (d + r) * (x * y) := by
    linarith [le_mul_of_one_le_right hd₀.le hxy, mul_le_mul_of_nonneg_left hzp hr₀.le]
  unfold Q edgeCap
  constructor
  · exact (mul_le_mul (le_add_of_nonneg_right (mul_pos hr₀ hb₀).le)
      (le_add_of_nonneg_right (mul_pos hr₀ hc₀).le) hy₀.le (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
  · have h₁ := mul_le_mul hpb hpc (by positivity) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hpd hδ.le
    linarith only [h₁, h₂]

theorem edge_lower (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (h : fricke (tr r) b c d x y z = 0) :
    (r - r⁻¹) * (x + y) ≤ edge r b c d x y z * Q r b c d x y z := by
  have hr₀ := zero_lt_one.trans hr
  have hp := lengthProduct_pos (two_le_trace hr₀) hb hx
  have ht := lengthProduct_pos (two_le_trace hr₀) hc hy
  have he := Q_product hr₀ h
  have hq := Q_pos hr hb hc hd hx hy hz
  have hn : 0 < Q r⁻¹ b c d x y z :=
    pos_of_mul_pos_right (he.symm ▸ mul_pos hp ht) hq.le
  have hl := log_lower hq hn (edge_eq_log_ratio hr hb hc hd hx hy hz h)
  rw [Q_difference hr₀] at hl
  have hδ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hr).trans hr)
  have ht₀ := zero_lt_two.trans_le (two_le_trace hr₀)
  have hbc := mul_pos (zero_lt_two.trans_le hb) (zero_lt_two.trans_le hc)
  have hk : 2 * (x + y) ≤ b * y + c * x + (r + r⁻¹) * (b * c + z) + 2 * d := by
    linarith [mul_le_mul_of_nonneg_right hb (zero_lt_two.trans hy).le,
      mul_le_mul_of_nonneg_right hc (zero_lt_two.trans hx).le,
      mul_pos ht₀ (add_pos hbc (zero_lt_two.trans hz))]
  linarith only [hl, mul_le_mul_of_nonneg_left hk hδ.le]

theorem edge_pos (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z) (h : fricke (tr r) b c d x y z = 0) :
    0 < edge r b c d x y z := by
  have hδ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hr).trans hr)
  have hl := (mul_pos hδ (show 0 < x + y by linarith)).trans_le (edge_lower hr hb hc hd hx hy hz h)
  exact pos_of_mul_pos_left hl (Q_pos hr hb hc hd hx hy hz).le

/-- Quantitative transfer from a bounded absolute product discrepancy to
an error relative to the actual weight of this directed edge. -/
theorem relative_log_bound {A B W S m M L γ : ℝ}
    (hm : 0 < m) (hγ : 0 < γ) (hw : 0 < W) (hs : 0 < S)
    (ha : m ≤ A) (hb : m ≤ B) (hcap : A ≤ M * m)
    (hgap : |A - B| ≤ L) (hlower : γ * S ≤ W * A) :
    |Real.log A - Real.log B| ≤ L * M / γ / S * W := by
  have hL := (abs_nonneg _).trans hgap
  have h₀ := (log_lipschitz_on_tail hm ha hb).trans (div_le_div_of_nonneg_right hgap hm.le)
  apply h₀.trans
  have hw' := hlower.trans (mul_le_mul_of_nonneg_left hcap hw.le)
  rw [show L * M / γ / S * W = L * M * W / (γ * S) by ring,
    div_le_div_iff₀ hm (mul_pos hγ hs)]
  linarith only [mul_le_mul_of_nonneg_left hw' hL]

end WP.V5.GenuineChildCut.FourBoundary

/-! The edge error at a genuine geodesic base is bounded by its own
logarithmic mass times the reciprocal of the larger retained trace. -/


namespace WP.V5.GenuineChildCut.FourBoundary

def diffCap (r b c d δ : ℝ) : ℝ :=
  (r ^ 2 - 1) * (2 * remCap (tr r) b c d / δ ^ 2 + d / r + r * b + r * c + (r ^ 2 + 1))

def relativeCap (r b c d δ : ℝ) : ℝ :=
  diffCap r b c d δ * edgeCap r b c d / (r - r⁻¹)

variable {r b c d t s z δ : ℝ}

private theorem endpoint_ge (hr : 1 < r) (hb : 2 ≤ b) (ht : 1 < t) :
    tr t ≤ endpointProduct r b t := by
  have h₁ := mul_pos (zero_lt_one.trans hr) (zero_lt_two.trans_le hb)
  have h₂ := div_pos (show 0 < r ^ 2 - 1 by nlinarith) (zero_lt_one.trans ht)
  unfold endpointProduct
  linarith

private theorem tr_gt (ht : 1 < t) : 2 < tr t := by
  have ht₀ := zero_lt_one.trans ht
  apply (mul_lt_mul_iff_left₀ ht₀).mp
  rw [tr, add_mul, inv_mul_cancel₀ ht₀.ne']
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]

theorem Q_endpoint_error (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (ht : 1 < t) (hs : 1 < s) (hz : 2 < z)
    (h : fricke (tr r) b c d (tr t) (tr s) z = 0)
    (hout : z ≤ exchange (tr r) b c d (tr t) (tr s) z)
    (hδ : 0 < δ) (htδ : δ * tr t ≤ t - t⁻¹) (hsδ : δ * tr s ≤ s - s⁻¹) :
    |Q r b c d (tr t) (tr s) z - endpointProduct r b t * endpointProduct r c s| ≤
      diffCap r b c d δ := by
  have hr₀ := zero_lt_one.trans hr
  have ht₀ := zero_lt_one.trans ht
  have hs₀ := zero_lt_one.trans hs
  have hb₀ := zero_lt_two.trans_le hb
  have hc₀ := zero_lt_two.trans_le hc
  obtain ⟨hl, hu⟩ := smaller_root_bound (two_le_trace hr₀) hb hc hd ht₀ hs₀
    (zero_lt_two.trans hz) h hout hδ htδ hsδ
  have hr₂ : 0 < r ^ 2 - 1 := by nlinarith
  have hd₀ := div_pos (zero_lt_two.trans_le hd) hr₀
  have h₁ := div_le_self (mul_pos hr₀ hb₀).le hs.le
  have h₂ := div_le_self (mul_pos hr₀ hc₀).le ht.le
  have h₃ := div_le_self (show 0 ≤ r ^ 2 + 1 by positivity)
    (one_le_mul_of_one_le_of_one_le ht.le hs.le)
  have h₄ := div_nonneg (mul_pos hr₀ hb₀).le hs₀.le
  have h₅ := div_nonneg (mul_pos hr₀ hc₀).le ht₀.le
  have h₆ : 0 ≤ (r ^ 2 + 1) / (t * s) := by positivity
  unfold small at hl hu
  rw [show r + r⁻¹ = tr r from rfl] at hu
  rw [Q_endpoint_difference hr₀ ht₀ hs₀, abs_mul, abs_of_pos hr₂]
  apply mul_le_mul_of_nonneg_left _ hr₂.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A common trace-discriminant margin and fixed peripheral data control
the entire frontier, uniformly in the two internal lengths. -/
theorem edge_relative_estimate (hr : 1 < r) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (ht : 1 < t) (hs : 1 < s) (hz : 2 < z)
    (h : fricke (tr r) b c d (tr t) (tr s) z = 0)
    (hout : z ≤ exchange (tr r) b c d (tr t) (tr s) z)
    (hδ : 0 < δ) (htδ : δ * tr t ≤ t - t⁻¹) (hsδ : δ * tr s ≤ s - s⁻¹) :
    |edge r b c d (tr t) (tr s) z - (endpoint r b t + endpoint r c s)| ≤
      relativeCap r b c d δ / max (tr t) (tr s) * edge r b c d (tr t) (tr s) z := by
  have hr₀ := zero_lt_one.trans hr
  have hb₀ := zero_lt_two.trans_le hb
  have hc₀ := zero_lt_two.trans_le hc
  have ht₀ := zero_lt_one.trans ht
  have hs₀ := zero_lt_one.trans hs
  have hx := tr_gt ht
  have hy := tr_gt hs
  have hx₀ := zero_lt_two.trans hx
  have hy₀ := zero_lt_two.trans hy
  have hγ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ hr).trans hr)
  have hS := hx₀.trans_le (le_max_left (tr t) (tr s))
  have hU := endpoint_ge hr hb ht
  have hV := endpoint_ge hr hc hs
  have hp := mul_le_mul hU hV hy₀.le (hx₀.le.trans hU)
  have hM : max (tr t) (tr s) ≤ tr t + tr s :=
    max_le (le_add_of_nonneg_right hy₀.le) (le_add_of_nonneg_left hx₀.le)
  have he := edge_lower hr hb hc hd hx hy hz h
  obtain ⟨hA, hB⟩ := Q_bounds hr hb hc hd hx hy hz hout
  rw [edge_minus_endpoints hr₀ hb₀ hc₀ ht₀ hs₀]
  exact relative_log_bound (mul_pos hx₀ hy₀) hγ (edge_pos hr hb hc hd hx hy hz h) hS
    hA hp hB (Q_endpoint_error hr hb hc hd ht hs hz h hout hδ htδ hsδ)
    ((mul_le_mul_of_nonneg_left hM hγ.le).trans he)

end WP.V5.GenuineChildCut.FourBoundary

import Papers.WP.Proof.Geometry.ActualCyclicSidePairing

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.CyclicBoundary

namespace WP.Geometry.HyperbolicDirichlet

/-- Two affine functions vanishing at a transverse endpoint pair are proportional.
The transverse condition refers to the actual center and endpoints, not a chosen line. -/
theorem affine_zero_pair_proportional (f g : ℂ →ᴬ[ℝ] ℝ) (c a b : ℂ)
    (ha : a - c ≠ 0) (hu : ((b - c) / (a - c)).im ≠ 0)
    (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0)
    (hfc : f c ≠ 0) (hgc : g c ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ x, f x = t * g x := by
  refine ⟨f c / g c, div_ne_zero hfc hgc, ?_⟩
  intro x
  let u := (b - c) / (a - c)
  let v := (x - c) / (a - c)
  let s := (v.re * u.im - v.im * u.re) / u.im
  let t := v.im / u.im
  have hr : x - c = s • (a - c) + t • (b - c) :=
    centre_basis_decomposition c a b x ha hu
  have hf := congrArg f.contLinear hr
  have hg := congrArg g.contLinear hr
  have ff (y : ℂ) : f.contLinear (y - c) = f y - f c := f.contLinear_map_vsub y c
  have gg (y : ℂ) : g.contLinear (y - c) = g y - g c := g.contLinear_map_vsub y c
  simp only [map_add, map_smul, ff, hfa, hfb, smul_eq_mul] at hf
  simp only [map_add, map_smul, gg, hga, hgb, smul_eq_mul] at hg
  have hf' : f x = (1 - s - t) * f c := by linarith
  have hg' : g x = (1 - s - t) * g c := by linarith
  rw [hf', hg']
  field_simp

/-- The original distance bisector determines its other actual site uniquely.
Proportionality is of the original (unnormalized) Klein distance formulas. -/
theorem kleinDistanceForm_site_rigidity (o q r : ℍ) (t : ℝ) (ht : t ≠ 0)
    (hq : q ≠ o) (h : ∀ w : ℂ, kleinDistanceForm o q w = t * kleinDistanceForm o r w) :
    q = r := by
  have h0 := h 0
  have h1 := h 1
  have hI := h Complex.I
  simp only [kleinDistanceForm, Complex.zero_re, Complex.zero_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero] at h0 h1 hI
  have hy : q.im = o.im + t * (r.im - o.im) := by linarith
  have hx : q.re = o.re + t * (r.re - o.re) := by
    have hh : o.im * (q.re - o.re - t * (r.re - o.re)) = 0 := by
      linear_combination (h1 - h0) / 2 + o.re * hy
    exact (mul_eq_zero.mp hh).resolve_left o.im_ne_zero |> fun hh => by linarith
  have hC : q.im * (o.re ^ 2 + o.im ^ 2) - o.im * (q.re ^ 2 + q.im ^ 2) =
      t * (r.im * (o.re ^ 2 + o.im ^ 2) - o.im * (r.re ^ 2 + r.im ^ 2)) := by
    linear_combination h0 - (hI / 2)
  have hn : (r.re - o.re) ^ 2 + (r.im - o.im) ^ 2 ≠ 0 := by
    intro hz
    have hrx : r.re = o.re := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith only [hz, sq_nonneg (r.im - o.im), sq_nonneg (r.re - o.re)]))
    have hry : r.im = o.im := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by nlinarith only [hz, sq_nonneg (r.re - o.re), sq_nonneg (r.im - o.im)]))
    apply hq
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change q.re = o.re
      rw [hx, hrx]
      ring
    · change q.im = o.im
      rw [hy, hry]
      ring
  have hp : o.im * t * (t - 1) * ((r.re - o.re)^2 + (r.im - o.im)^2) = 0 := by
    rw [hx, hy] at hC
    nlinarith only [hC]
  have ht1 : t = 1 := by
    have := (mul_eq_zero.mp hp).resolve_right hn
    have := (mul_eq_zero.mp this).resolve_left (mul_ne_zero o.im_ne_zero ht)
    linarith
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change q.re = r.re
    rw [hx, ht1]
    ring
  · change q.im = r.im
    rw [hy, ht1]
    ring

end WP.Geometry.HyperbolicDirichlet

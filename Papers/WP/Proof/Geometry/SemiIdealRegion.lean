import Papers.WP.Proof.Geometry.SemiIdealChart

noncomputable section
open scoped UpperHalfPlane ENNReal
open Set MeasureTheory

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The actual open region bounded by two vertical geodesics and the
semicircle centered at c of radius R, with the common ideal vertex infinity.
This definition uses the original upper-half-plane coordinates. -/
def semiIdealTriangle (c R a b : ℝ) : Set ℍ :=
  {z | c + R * Real.cos b < z.re ∧ z.re < c + R * Real.cos a ∧
    R ^ 2 < (z.re - c) ^ 2 + z.im ^ 2}

def triangleParameters (a b : ℝ) : Set (ℝ × ℝ) := (Ioo a b) ×ˢ (Ioi 0)

theorem triangleParameters_subset (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    triangleParameters a b ⊆ (Ioo 0 Real.pi) ×ˢ (univ : Set ℝ) := by
  intro p hp
  exact ⟨⟨ha.trans_lt hp.1.1, hp.1.2.trans_le hb⟩, mem_univ _⟩

theorem circle_identity (R θ : ℝ) :
    (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
  have h := congrArg (fun x : ℝ => R ^ 2 * x) (Real.sin_sq_add_cos_sq θ)
  nlinarith

theorem fanPair_triangle_inequalities (c R a b : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hb : b ≤ Real.pi) (p : ℝ × ℝ) (hp : p ∈ triangleParameters a b) :
    c + R * Real.cos b < (fanPair c R p).1 ∧
      (fanPair c R p).1 < c + R * Real.cos a ∧
      R ^ 2 < ((fanPair c R p).1 - c) ^ 2 + (fanPair c R p).2 ^ 2 := by
  have hθ : p.1 ∈ Ioo 0 Real.pi := (triangleParameters_subset a b ha hb hp).1
  have hba : Real.cos b < Real.cos p.1 :=
    Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨(hθ.1.trans hp.1.2).le, hb⟩ hp.1.2
  have hab : Real.cos p.1 < Real.cos a :=
    Real.strictAntiOn_cos ⟨ha, (hp.1.1.trans hθ.2).le⟩ ⟨hθ.1.le, hθ.2.le⟩ hp.1.1
  refine ⟨by simpa only [fanPair, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hba hR) c,
    by simpa only [fanPair, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hab hR) c, ?_⟩
  have hs : 0 < R * Real.sin p.1 := mul_pos hR (Real.sin_pos_of_mem_Ioo hθ)
  have ht : R * Real.sin p.1 < R * Real.sin p.1 * Real.exp p.2 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hp.2) hs
  dsimp only [fanPair]
  rw [add_sub_cancel_left]
  nlinarith [circle_identity R p.1]

theorem exists_fanPair_of_mem_triangle (c R a b : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (z : ℍ) (hz : z ∈ semiIdealTriangle c R a b) :
    ∃ p ∈ triangleParameters a b, fanPair c R p = (z.re, z.im) := by
  let x := (z.re - c) / R
  have hxlo : -1 < x := by
    apply (lt_div_iff₀ hR).mpr
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos b) hR.le
    have hleft := hz.1
    nlinarith
  have hxhi : x < 1 := by
    apply (div_lt_iff₀ hR).mpr
    have h := mul_le_mul_of_nonneg_left (Real.cos_le_one a) hR.le
    have hright := hz.2.1
    nlinarith
  let θ := Real.arccos x
  have hxcos : Real.cos θ = x := Real.cos_arccos hxlo.le hxhi.le
  have hxlower : Real.cos b < x := (lt_div_iff₀ hR).mpr (by linarith [hz.1])
  have hxupper : x < Real.cos a := (div_lt_iff₀ hR).mpr (by linarith [hz.2.1])
  have hθa : a < θ := by
    have h := Real.arccos_lt_arccos hxlo.le hxupper (Real.cos_le_one a)
    rwa [Real.arccos_cos ha (hab.trans hb)] at h
  have hθb : θ < b := by
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos b) hxlower hxhi.le
    rwa [Real.arccos_cos (ha.trans hab) hb] at h
  have hθ : θ ∈ Ioo 0 Real.pi := ⟨ha.trans_lt hθa, hθb.trans_le hb⟩
  have hs : 0 < R * Real.sin θ := mul_pos hR (Real.sin_pos_of_mem_Ioo hθ)
  have hxre : R * Real.cos θ = z.re - c := by
    rw [hxcos]
    dsimp only [x]
    exact mul_div_cancel₀ _ hR.ne'
  have hys : R * Real.sin θ < z.im := by
    have h := circle_identity R θ
    rw [hxre] at h
    nlinarith [hz.2.2, z.im_pos]
  let t := Real.log (z.im / (R * Real.sin θ))
  have ht : 0 < t := Real.log_pos ((one_lt_div hs).mpr hys)
  refine ⟨(θ, t), ⟨⟨hθa, hθb⟩, ht⟩, ?_⟩
  apply Prod.ext
  · change c + R * Real.cos θ = z.re
    rw [hxre]
    ring
  · change R * Real.sin θ * Real.exp t = z.im
    rw [show Real.exp t = z.im / (R * Real.sin θ) from Real.exp_log (div_pos z.im_pos hs)]
    exact mul_div_cancel₀ _ hs.ne'

/-- Exact image of the genuine geometric region under the original complex
coordinates. This identifies, rather than postulates, its parametrization. -/
theorem complex_image_semiIdealTriangle (c R a b : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    UpperHalfPlane.coe '' semiIdealTriangle c R a b =
      Complex.measurableEquivRealProd.symm '' (fanPair c R '' triangleParameters a b) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, hp, he⟩ := exists_fanPair_of_mem_triangle c R a b hR ha hab hb w hw
    exact ⟨fanPair c R p, ⟨p, hp, rfl⟩, by rw [he]; rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hy := fanPair_im_pos c R hR p (triangleParameters_subset a b ha hb hp).1
    let w : ℍ := ⟨Complex.measurableEquivRealProd.symm (fanPair c R p), hy⟩
    exact ⟨w, fanPair_triangle_inequalities c R a b hR ha hb p hp, rfl⟩

theorem measurableSet_triangleParameters (a b : ℝ) : MeasurableSet (triangleParameters a b) :=
  measurableSet_Ioo.prod measurableSet_Ioi

theorem isOpen_semiIdealTriangle (c R a b : ℝ) : IsOpen (semiIdealTriangle c R a b) := by
  apply (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
  exact (isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
    (isOpen_lt continuous_const (((UpperHalfPlane.continuous_re.sub continuous_const).pow 2).add
      (UpperHalfPlane.continuous_im.pow 2)))

end WP.Geometry.HyperbolicGaussBonnet

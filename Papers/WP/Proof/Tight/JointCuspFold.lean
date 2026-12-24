import Papers.WP.Proof.Topology.Crosscut.UnitDiskContinuousCrossing
import Papers.WP.Proof.Tight.JointCuspSecant

/-! Interlacing boundary endpoints force two arcs in the open upper
half-plane to meet. Normalize the endpoints by an explicit disk map. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut.CuspFold
open Set Function WP.Topology.DiskCrosscut
open scoped unitInterval

variable (x y : ℝ)

def top (z : ℂ) := (z - x) - ((y : ℂ) - z) * Complex.I

def base (z : ℂ) := (z - x) + ((y : ℂ) - z) * Complex.I

def bend (z : ℂ) := top x y z / base x y z

lemma regular (h : x < y) (z : ℂ) (hz : 0 ≤ z.im) : base x y z ≠ 0 := by
  intro he
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp [base] at h₁ h₂
  linarith

lemma one (h : x < y) : bend x y x = -1 ∧ bend x y y = 1 := by
  have hx := regular x y h x (by simp)
  have hy := regular x y h y (by simp)
  rw [bend, bend, div_eq_iff hx, div_eq_iff hy]
  simp [top, base]

lemma energy (z : ℂ) :
    ‖base x y z‖ ^ 2 - ‖top x y z‖ ^ 2 = 4 * (y - x) * z.im := by
  simp [Complex.sq_norm, Complex.normSq_apply, base, top]
  ring

lemma inside (h : x < y) (z : ℂ) (hz : 0 < z.im) : ‖bend x y z‖ < 1 := by
  have hp := norm_pos_iff.mpr (regular x y h z hz.le)
  rw [bend, norm_div, div_lt_one hp]
  have he := energy x y z
  have hd : 0 < y - x := sub_pos.mpr h
  have hm : 0 < 4 * (y - x) * z.im := by positivity
  nlinarith [norm_nonneg (top x y z)]

lemma rim (h : x < y) (u : ℝ) :
    ‖bend x y u‖ = 1 ∧
      (bend x y u).im = 2 * (u - x) * (u - y) / Complex.normSq (base x y u) := by
  have hz := regular x y h u (by simp)
  constructor
  · rw [bend, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hz)]
    have he := energy x y u
    rw [Complex.ofReal_im, mul_zero] at he
    nlinarith [norm_nonneg (base x y u), norm_nonneg (top x y u)]
  rw [bend, Complex.div_im]
  simp only [top, base, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma injective (h : x < y) (z w : ℂ) (hz : 0 ≤ z.im) (hw : 0 ≤ w.im)
    (he : bend x y z = bend x y w) : z = w := by
  have he' := (div_eq_div_iff (regular x y h z hz) (regular x y h w hw)).mp he
  have he'' : 2 * Complex.I * ((y : ℂ) - x) * (z - w) = 0 := by
    simp only [top, base] at he'
    linear_combination he'
  have hxy : (y : ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp he'').resolve_left (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hxy))

def lift (h : x < y) (f : C(I, ℂ)) (hf : ∀ s, 0 ≤ (f s).im) : C(I, ℂ) :=
  ⟨fun s => bend x y (f s), by
    refine Continuous.div ?_ ?_ (fun s => regular x y h _ (hf s))
    · unfold top
      fun_prop
    unfold base
    fun_prop⟩

lemma closed (f : C(I, ℂ)) (s t : ℝ) (hs : f 0 = s) (ht : f 1 = t)
    (hf : ∀ r ∈ Ioo (0 : I) 1, 0 < (f r).im) (u : I) : 0 ≤ (f u).im := by
  rcases eq_or_ne u 0 with h | h
  · simp [h, hs]
  rcases eq_or_ne u 1 with h' | h'
  · simp [h', ht]
  exact (hf u (unitInterval_interior_of_ne_endpoints h h')).le

theorem crossing (u v : ℝ) (h₀ : x < u) (h₁ : u < y) (h₂ : y < v)
    (a b : C(I, ℂ)) (ha : a 0 = x) (ha' : a 1 = y) (hb : b 0 = u) (hb' : b 1 = v)
    (hA : ∀ r ∈ Ioo (0 : I) 1, 0 < (a r).im) (hB : ∀ r ∈ Ioo (0 : I) 1, 0 < (b r).im) :
    ∃ s ∈ Ioo (0 : I) 1, ∃ t ∈ Ioo (0 : I) 1, a s = b t := by
  have h := h₀.trans h₁
  have hA' := closed a x y ha ha' hA
  have hB' := closed b u v hb hb' hB
  let U := lift x y h a hA'
  let V := lift x y h b hB'
  have hu : U 0 = -1 := by change bend x y (a 0) = _; rw [ha, (one x y h).1]
  have hv : U 1 = 1 := by change bend x y (a 1) = _; rw [ha', (one x y h).2]
  have hw : V 0 = bend x y u := congrArg (bend x y) hb
  have hz : V 1 = bend x y v := congrArg (bend x y) hb'
  have hi : (V 0).im * (V 1).im < 0 := by
    rw [hw, hz, (rim x y h u).2, (rim x y h v).2]
    have hp (r : ℝ) := Complex.normSq_pos.mpr (regular x y h r (by simp))
    have hn := mul_neg_of_pos_of_neg (mul_pos zero_lt_two (sub_pos.mpr h₀)) (sub_neg.mpr h₁)
    have hq := mul_pos (mul_pos zero_lt_two (sub_pos.mpr (h.trans h₂))) (sub_pos.mpr h₂)
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hn (hp u)) (div_pos hq (hp v))
  obtain ⟨s, hs, t, ht, he⟩ := unitDisk_continuous_crossing U V hu hv
    (fun r hr => inside x y h _ (hA r hr)) (fun r hr => inside x y h _ (hB r hr))
    (by rw [hw, (rim x y h u).1]) (by rw [hz, (rim x y h v).1]) hi
  exact ⟨s, hs, t, ht, injective x y h _ _ (hA' s) (hB' t) he⟩

end WP.V5.GenuineChildCut.CuspFold
end

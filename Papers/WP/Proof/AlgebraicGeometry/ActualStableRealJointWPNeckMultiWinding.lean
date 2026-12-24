import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleContinuity

/-! The normalized winding condition can be tested at any positive period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set Metric Function
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Pieces Physical
namespace Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

def UnitWinding (f : ℝ → ℂ) : Prop :=
  ∃ (G : ℝ → ℂ) (k : ℝ), Continuous G ∧ 0 < k ∧ (∀ a, Complex.exp (G a) = f a) ∧
    ∀ a, G (a+k) = G a + (k : ℂ) * Ω

variable {f H : ℝ → ℂ} {k : ℝ}

theorem drift_step (hc : Continuous H) (he : ∀ a, Complex.exp (H a) = f a)
    (hp : Periodic f k) (s : ℝ) :
    drift H (s+k) = drift H s + drift H k := by
  have h := drift_congr (H := fun a => H (a+k))
    (hc.comp (continuous_id.add continuous_const)) hc
    (fun a => by rw [he,he,hp])
  have hu := congrFun h s
  simp only [drift,zero_add,Complex.sub_im] at hu ⊢
  linear_combination hu

theorem true_increment (hc : Continuous H) (he : ∀ a, Complex.exp (H a) = f a)
    (hp : Periodic f k) (h : drift H k = 0) (s : ℝ) :
    H (s+k) = H s + (k : ℂ) * Ω := by
  have hh := drift_step hc he hp s
  rw [h,add_zero] at hh
  have hv := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (H (s+k)) = Complex.exp (H s) by rw [he,he,hp])
  obtain ⟨m,hm⟩ := hv
  apply Complex.ext
  · rw [hm]
    simp
  simp only [drift,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,
    Complex.im_ofNat] at hh ⊢
  field_simp at hh
  linarith

theorem unitWinding_iff (hc : Continuous H) (he : ∀ a, Complex.exp (H a) = f a)
    (hk : 0 < k) (hp : Periodic f k) :
    UnitWinding f ↔ drift H k = 0 := by
  constructor
  · rintro ⟨G,l,hd,hl,hg,hq⟩
    have h := correction_shift hd hl hq k
    have hh := drift_congr (H := fun s => G (s+k))
      (hd.comp (continuous_id.add continuous_const)) hd (fun s => by rw [hg,hg,hp])
    unfold correction at h
    rw [hh] at h
    rw [drift_congr hc hd (fun a => (he a).trans (hg a).symm)]
    unfold drift
    linarith
  exact fun h => ⟨H,k,hc,hk,he,true_increment hc he hp h⟩

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

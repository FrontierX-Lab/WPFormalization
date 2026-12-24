import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSlope

/-! The local degree of a conformal source and target separated by a supported frame change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

def positive (f : ℂ → ℂ) : Prop :=
  ∀ᶠ (r : ℝ) in 𝓝[>] (0:ℝ),
    ∃ (hc : Continuous fun z : Circle => f (z * (r:ℂ)) - f 0)
      (hn : ∀ z : Circle, f (z * (r:ℂ)) - f 0 ≠ 0),
      turn _ hc hn = 1

theorem positive_coordinate {f : ℂ → ℂ} {a : ℂ}
    (h : HasDerivAt f a 0) (ha : a ≠ 0) (hd : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z) :
    positive f := by
  obtain ⟨U,hU,hg⟩ := turn_regular h ha hd
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  let γ (z : Circle) := (z : ℂ) * r
  have hc : Continuous γ := continuous_subtype_val.mul continuous_const
  have hn (z : Circle) : γ z ≠ 0 := mul_ne_zero z.coe_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne')
  have hu (z : Circle) : γ z ∈ U := by
    apply he
    simp only [γ,mem_ball_zero_iff,norm_mul,Circle.norm_coe,one_mul,
      Complex.norm_real,Real.norm_of_nonneg hr.1.le]
    exact hr.2
  obtain ⟨ht,hf,hh⟩ := hg γ hc hn hu
  exact ⟨_,_,hh.trans ((turn_value (hn := hn) (hp := hn) rfl).trans (turn_radius hr.1))⟩

theorem positive_frame {f : ℂ → ℂ} (h : positive f)
    (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hc : IsCompact K) (hh : EqOn H id Kᶜ) :
    positive (H ∘ f) := by
  filter_upwards [h] with r hr
  obtain ⟨ht,hn,he⟩ := hr
  have hm : Continuous (fun z : Circle => f (z * (r:ℂ))) := by
    simpa [Pi.add_def] using ht.add (continuous_const (y := f 0))
  have h' := turn_frame H hc hh (f 0) (fun z => sub_ne_zero.mp (hn z)) hm
  exact ⟨_, _, h'.symm.trans he⟩

theorem positive_change {f g : ℂ → ℂ} {a : ℂ} (hf : positive f)
    (hc : ContinuousAt f 0) (h : HasDerivAt g a (f 0)) (ha : a ≠ 0)
    (hd : ∀ᶠ z in 𝓝 (f 0), ContinuousAt g z) :
    positive (g ∘ f) := by
  obtain ⟨U,hU,hg⟩ := turn_regular h ha hd
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds hU)
  filter_upwards [hf, Ioo_mem_nhdsGT hε] with r hr hr'
  obtain ⟨ht,hn,he⟩ := hr
  have hm : Continuous (fun z : Circle => f (z * (r:ℂ))) := by
    simpa [Pi.add_def] using ht.add (continuous_const (y := f 0))
  have hv (z : Circle) : f (z * (r:ℂ)) ∈ U := by
    apply hu
    simpa only [mem_ball_zero_iff,norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,
      Real.norm_of_nonneg hr'.1.le] using hr'.2
  obtain ⟨_,_,h'⟩ := hg _ hm (fun z => sub_ne_zero.mp (hn z)) hv
  exact ⟨_,_,h'.trans he⟩

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

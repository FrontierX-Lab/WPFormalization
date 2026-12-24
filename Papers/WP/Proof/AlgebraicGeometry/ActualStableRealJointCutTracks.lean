import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnBound

/-! The determinant identity extends from the regular locus by continuity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


variable {a : ℝ} {x : RealModel d} {μ δ : RealModel d → ℝ} {θ : RealModel d → Alt d 1}
  {H : RealModel d → Alt d 2} {Ω : Alt d 2}


def Tracks (a : ℝ) (μ : V → ℝ) (θ : V → Alt d 1) (H : V → Alt d 2)
    (Ω : Alt d 2) (x : V) : Prop :=
  μ x < a → ∀ δ : V → ℝ, ContDiffAt ℝ ∞ δ x → 0 < δ x →
    let Z := Ω + correction a (δ x) (μ x) • H x
    liouville (Ω + turn a μ δ θ H x) =
      factor a (δ x) (μ x) * liouville Z +
        (liouville (Z + edge a μ δ θ x) - liouville Z)

theorem BandActive.tracks {Q : V → Alt d 2} (h : BandActive a μ θ H x)
    (hc : ContinuousAt Q x) (ht : ∃ᶠ y in 𝓝 x, Turns a μ θ H (Q y) y) :
    Tracks a μ θ H (Q x) x := by
  intro ha δ hs hp
  have h₀ := h.continuous hs hp
  rcases h with h | ⟨hm, hθ, hH⟩
  · exact (ha.not_ge h.self_of_nhds).elim
  have ht' := (continuousAt_const (y := a) |>.sub hm.continuousAt).div hs.continuousAt hp.ne'
  have h₁ : ContinuousAt (fun y => correction a (δ y) (μ y)) x :=
    hs.continuousAt.mul (ramp_smooth.continuous.continuousAt.comp ht')
  have h₂ : ContinuousAt (fun y => factor a (δ y) (μ y)) x :=
    continuousAt_const.sub ((ramp_smooth.continuous_deriv (by simp)).continuousAt.comp ht')
  have h₃ := (slope_continuous.continuousAt.comp ht').smul (hs.continuousAt_fderiv (by simp))
  have h₄ := ((ContinuousLinearMap.smulRightL ℝ V (Alt d 1)).continuous.continuousAt.comp
    h₃).clm_apply hθ
  have he : ContinuousAt (edge a μ δ θ) x :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp
      h₄
  have hZ := hc.add (h₁.smul hH)
  have hL := (liouville_continuous d).continuousAt.comp hZ
  have hR := (h₂.mul hL).add (((liouville_continuous d).continuousAt.comp (hZ.add he)).sub hL)
  have hW := (liouville_continuous d).continuousAt.comp (hc.add h₀)
  by_contra hn
  obtain ⟨y, hy, hy', hh⟩ := (ht.and_eventually ((hm.continuousAt.eventually
    (gt_mem_nhds ha)).and ((hW.sub hR).eventually_ne (sub_ne_zero.mpr hn)))).exists
  exact hh (sub_eq_zero.mpr (hy.density hy' δ))

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

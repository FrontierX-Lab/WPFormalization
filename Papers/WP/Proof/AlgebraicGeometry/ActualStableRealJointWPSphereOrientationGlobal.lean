import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationRegular

/-! Consistent sign of a density read by local one-to-one coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami

variable {f : ℂ → ℂ} {x y a : ℂ} {r : ℝ}

theorem sign_propagation {D : Set ℂ} {d : ℂ → ℝ} (hc : IsPreconnected D)
    (h : ∀ z ∈ D, ∃ (f : ℂ → ℂ) (U : Set ℂ), U ∈ 𝓝 z ∧ InjOn f U ∧
      ∀ y ∈ U, DifferentiableAt ℝ f y ∧ (fderiv ℝ f y).det = d y)
    (hx : x ∈ D) (hn : d x < 0) (hy : y ∈ D) : d y ≤ 0 := by
  let S := {z | ∀ᶠ w in 𝓝 z, d w ≤ 0}
  let T := {z | ∀ᶠ w in 𝓝 z, 0 ≤ d w}
  have hs : IsOpen S := isOpen_setOfPred_eventually_nhds
  have ht : IsOpen T := isOpen_setOfPred_eventually_nhds
  have hU : D ⊆ S ∪ T := by
    intro z hz
    obtain ⟨f, U, hu, hi, hf⟩ := h z hz
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hu
    by_cases hp : ∃ t ∈ ball z r, 0 < d t
    · right
      obtain ⟨t, ht', hd⟩ := hp
      change ∀ᶠ w in 𝓝 z, 0 ≤ d w
      filter_upwards [ball_mem_nhds z hr] with w hw
      rw [← (hf w (hb hw)).2]
      exact determinant_same_sign (fun u hu' => (hf u (hb hu')).1) (hi.mono hb)
        ht' hw (hd.trans_eq (hf t (hb ht')).2.symm)
    left
    change ∀ᶠ w in 𝓝 z, d w ≤ 0
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact le_of_not_gt fun he => hp ⟨w, hw, he⟩
  have hx' : x ∈ S := (hU hx).resolve_right (fun h' =>
    hn.not_ge (show ∀ᶠ w in 𝓝 x, 0 ≤ d w from h').self_of_nhds)
  by_contra! hp
  have hy' : y ∈ T := (hU hy).resolve_left (fun h' =>
    hp.not_ge (show ∀ᶠ w in 𝓝 y, d w ≤ 0 from h').self_of_nhds)
  obtain ⟨z, hz, h₀, h₁⟩ := hc S T hs ht hU ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
  obtain ⟨f, U, hu, hi, hf⟩ := h z hz
  have hh := (show ∀ᶠ w in 𝓝 z, d w ≤ 0 from h₀).and
    (show ∀ᶠ w in 𝓝 z, 0 ≤ d w from h₁)
  obtain ⟨V, hv, ho, hv'⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hh)
  obtain ⟨w, hw, he⟩ := planar_regular ho ⟨z, hv'⟩ (fun t h' => (hf t (hv h').1).1)
    (hi.mono (fun _ h' => (hv h').1))
  obtain ⟨hw', ha, hb⟩ := hv hw
  exact he ((hf w hw').2.trans (le_antisymm ha hb))

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere

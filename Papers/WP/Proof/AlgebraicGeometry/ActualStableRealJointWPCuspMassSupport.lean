import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspGeoMass

/-! Local integration on moving disks, including regular centres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}


theorem mass_congr (hf : ∃ s > 0, IntegrableOn f (ball (0 : ℂ) s))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → g z = f z) :
    ∃ s > 0, IntegrableOn g (ball (0 : ℂ) s) := by
  obtain ⟨t, ht, hf⟩ := hf
  obtain ⟨s, hs, he⟩ := Metric.mem_nhds_iff.mp (he.and (ball_mem_nhds 0 ht))
  refine ⟨s, hs, (hf.mono_set fun _ hz => (he hz).2).congr ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae no_origin] with z hz hn
  exact ((he hz).1 hn).symm

theorem mass_regular (hf : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt f z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt g z) :
    (∃ t > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * f z) (ball (0 : ℂ) t)) ∧
    (∃ t > 0, IntegrableOn (fun z => Real.exp (g z) * f z) (ball (0 : ℂ) t)) := by
  obtain ⟨r, hr, hi⟩ := inverse_scale
  obtain ⟨s, hs, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hf.and hg).and (ball_mem_nhds 0 hr))
  have hf' : ContinuousOn f (D s) := fun _ hz => (h hz).1.1.continuousWithinAt
  have hg' : ContinuousOn g (D s) := fun _ hz => (h hz).1.2.continuousWithinAt
  exact ⟨⟨s, hs, ((hi.mono_set fun _ hz => (h hz).2).mul_continuousOn hf'
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall⟩,
    ⟨s, hs, ((hg'.rexp.mul hf').integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall⟩⟩

theorem mass_weighted (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → ContinuousAt f z)
    (hi : ∃ t > 0, IntegrableOn f (ball (0 : ℂ) t)) :
    Integrable (fun z => w z * f z) := by
  obtain ⟨t, ht, hi⟩ := hi
  have hk : IsCompact (tsupport w) := hw.compact
  have hc : ContinuousOn f (tsupport w \ ball (0 : ℂ) t) := by
    intro z hz
    have hn : z ≠ 0 := by rintro rfl; exact hz.2 (mem_ball_self ht)
    exact (hf z hz.1 hn).continuousWithinAt
  have h : IntegrableOn f (tsupport w) := by
    apply (hi.union (hc.integrableOn_compact (hk.diff isOpen_ball))).mono_set
    exact fun _ hz => or_iff_not_imp_left.mpr fun he => ⟨hz, he⟩
  have hm := h.mul_continuousOn hw.smooth.continuous.continuousOn hk
  have hh : Integrable (fun z => f z * w z) :=
    hm.integrable_of_forall_notMem_eq_zero fun _ hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  simpa only [mul_comm] using hh

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

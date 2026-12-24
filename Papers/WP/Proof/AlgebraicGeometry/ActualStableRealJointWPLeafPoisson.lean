import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafAngular

/-! Joint smoothness across a puncture from harmonicity on slices and an exterior smooth circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary


open InnerProductSpace Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    {W : E × ℂ → ℝ} {x : E} {R : ℝ}

def fromCircle (W : E × ℂ → ℝ) (R : ℝ) (q : (E × ℂ) × ℝ) : ℝ :=
  (herglotzRieszKernel 0 q.1.2 (circleMap 0 R q.2)).re * W (q.1.1, circleMap 0 R q.2)

omit [LocallyCompactSpace E] in
theorem from_circle_smooth {s : Set E} (hR : 0 < R)
    (h : ∀ y ∈ s, ∀ z : ℂ, ‖z‖ = R → ContDiffAt ℝ ∞ W (y, z)) :
    OnCircle (fromCircle W R) (s ×ˢ ball 0 R) := by
  rintro ⟨y, z⟩ ⟨hy, hz⟩ t -
  let f (q : (E × ℂ) × ℝ) := circleMap 0 R q.2
  let g (q : (E × ℂ) × ℝ) := q.1.2
  let p := ((y, z), t)
  have hf : ContDiffAt ℝ ∞ f p := ((contDiff_circleMap _ _).comp contDiff_snd).contDiffAt
  have hg : ContDiffAt ℝ ∞ g p := contDiffAt_snd.comp _ contDiffAt_fst
  have hR' : ‖f p‖ = R := (norm_circleMap_zero R t).trans (abs_of_pos hR)
  have hu : f p - g p ≠ 0 := by
    rw [mem_ball_zero_iff] at hz
    exact sub_ne_zero.mpr fun he => hz.ne ((congrArg norm he).symm.trans hR')
  have hh := (hf.add hg).mul ((hf.sub hg).inv hu)
  have hw := (h y hy (f p) hR').comp p ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk hf)
  have hi := (Complex.reCLM.contDiff.contDiffAt.comp p hh).mul hw
  unfold fromCircle herglotzRieszKernel
  simp only [sub_zero, div_eq_mul_inv]
  exact hi

theorem smooth_harmonic_family
    (hh : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), HarmonicAt (fun w => W (p.1, w)) p.2)
    (hs : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ 0 → ContDiffAt ℝ ∞ W p) :
    ContDiffAt ℝ ∞ W (x, 0) := by
  obtain ⟨R, hR, hr⟩ := Metric.mem_nhds_iff.mp (hh.and hs)
  let K := ball x (R/2) ×ˢ ball (0 : ℂ) (R/2)
  have hK : IsOpen K := isOpen_ball.prod isOpen_ball
  have hx : (x, (0 : ℂ)) ∈ K :=
    ⟨mem_ball_self (half_pos hR), mem_ball_self (half_pos hR)⟩
  have hu (y : E) (hy : y ∈ ball x (R/2)) (w : ℂ) (hw : w ∈ closedBall 0 (R/2)) :
      HarmonicAt (fun z => W (y, z)) w ∧ (w ≠ 0 → ContDiffAt ℝ ∞ W (y, w)) := by
    have ha := half_lt_self hR
    apply hr (a := (y, w))
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hy).trans ha, (mem_closedBall.mp hw).trans_lt ha⟩
  have h : OnCircle (fromCircle W (R/2)) K := by
    apply from_circle_smooth (half_pos hR)
    intro y hy z hz
    exact (hu y hy z (mem_closedBall_zero_iff.mpr hz.le)).2
      (norm_pos_iff.mp (hz.symm ▸ half_pos hR))
  have hd := (angular_integral hK h).contDiffAt (hK.mem_nhds hx)
  apply (contDiffAt_const (c := (2 * π)⁻¹) |>.mul hd).congr_of_eventuallyEq
  filter_upwards [hK.eventually_mem hx] with p hp
  have hf : HarmonicOnNhd (fun z => W (p.1, z)) (closedBall 0 (R/2)) :=
    fun w hw => (hu p.1 hp.1 w hw).1
  exact (hf.circleAverage_re_herglotzRieszKernel_smul hp.2).symm

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

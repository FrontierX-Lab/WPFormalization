import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreAtlasMetric

/-! The actual moving frame admits a unit-speed coordinate and a developing branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open scoped UpperHalfPlane
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Liouville WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.BorderedWP

variable (U V : UniformizesCurves hr) (r : unit K₀ ≅ markedCotangent F 0)
local notation "Γ₀" => linearGroup (markedImage (Classical.choose (U (retainedCurve hr F))))
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ₀)
local notation "P₀" => develop hr U (retainedCurve hr F)

def NormalizedBranch (b : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ b 0 ∧ deriv b 0 ≠ 0 ∧
    ∃ (A : AtMark F) (x : Retained.Chart F 0) (t : ℂ → ℂ),
      t 0 = 0 ∧ AnalyticAt ℂ t 0 ∧ deriv t 0 * A.frameValue x r = 1 ∧
      ∀ᶠ w in 𝓝 0, ∃ v : ℍ, ↑v = b w ∧
        P₀ (parametrization hr (C := retainedCurve hr F) A.D (t w)) = oldPoint Γ₀ (π₀ v)

theorem normalized_exists : ∃ b, NormalizedBranch hr U r b := by
  let A := atMarkDisc hr F
  let x := (chart_exists F 0).some
  let c := A.frameValue x r
  have hc : c ≠ 0 := A.frame_nonzero x r
  let t (z : ℂ) := c⁻¹ * z
  have ht : AnalyticAt ℂ t 0 := analyticAt_const.mul analyticAt_id
  have hz : t 0 = 0 := mul_zero _
  have ht' : deriv t 0 = c⁻¹ := by
    exact ((hasDerivAt_id' (0 : ℂ)).const_mul c⁻¹).deriv.trans (mul_one _)
  have ho := hyperbolic_ordinary hr U (C := retainedCurve hr F) A.D
    (mem_ball_self (x := (0 : ℂ)) A.D.pos)
    (fun i => by rw [A.center]; exact free_position hr i)
  obtain ⟨a, ha⟩ := regular_area
    (uniformized_disk hr (C := retainedCurve hr F) P₀ A.D (mem_ball_self A.D.pos)) ho
  have hd := ha.self_of_nhds
  have hu : AnalyticAt ℂ a (t 0) := hz.symm ▸ hd.1
  refine ⟨a ∘ t, hu.comp ht, ?_, A, x, t, hz, ht, ?_, ?_⟩
  · rw [deriv_comp 0 hu.differentiableAt ht.differentiableAt, ht', hz]
    exact mul_ne_zero hd.2.1 (inv_ne_zero hc)
  · rw [ht']
    exact inv_mul_cancel₀ hc
  have hl := ht.continuousAt.tendsto
  rw [hz] at hl
  exact (hl.eventually ha).mono fun _ h => h.2.2.2.2

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

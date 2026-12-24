import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDisk

/-! A hyperbolic loop cannot lie in a punctured coordinate disc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)

theorem waist_punctured_loop (c : Γ) (hc : 2 < |Matrix.trace c.val.val|)
    {d : ℝ} (hd : 0 < d) (F : ℂ → FilledPoint Γ)
    (hf : ∀ z ∈ closedBall (0 : ℂ) d, ContinuousAt F z)
    (ho : F 0 ∉ range (oldPoint Γ))
    (hs : ∀ z ∈ closedBall (0 : ℂ) d, z ≠ 0 → F z ∈ range (oldPoint Γ))
    (l : ℝ → ℍ) (hl : Continuous l) (he : l 1 = c.val • l 0)
    (b : ℝ → ℂ) (hb : Continuous b) (hx : b 0 = b 1)
    (hm : ∀ t, F (b t) = oldPoint Γ (π₀ (l t))) :
    ∃ t, d < ‖b t‖ := by
  classical
  by_contra! h
  have hmem (t : ℝ) : b t ∈ closedBall (0 : ℂ) d := mem_closedBall_zero_iff.mpr (h t)
  obtain ⟨q,hq⟩ : ∃ q, F 0 = newPoint Γ q := by
    cases hq : F 0 with
    | inl y => exact False.elim (ho ⟨y,hq.symm⟩)
    | inr q => exact ⟨q,rfl⟩
  obtain ⟨U,hU,hu⟩ := cusp_exclusion Γ c hc q
  have h₀' : (0 : ℂ) ∈ closedBall 0 d := mem_closedBall_self hd.le
  obtain ⟨H,hH,h₀,hD,hN,h₁⟩ :=
    shrink_puncture h₀' ((hf 0 h₀').preimage_mem_nhds (hq.symm ▸ hU))
  have hn (t : ℝ) : b t ≠ 0 := fun h' =>
    ho ⟨_,(hm t).symm.trans (congrArg F h')⟩
  let k := fun t : unitInterval × ℝ => H (t.1, b t.2)
  have hk : Continuous k := hH.comp (continuous_fst.prodMk (hb.comp continuous_snd))
  have hW (t : unitInterval × ℝ) := hD t.1 _ (hmem t.2)
  have hK (t : unitInterval × ℝ) : F (k t) ∈ range (oldPoint Γ) :=
    hs _ (hW t) (hN _ _ (hn t.2))
  obtain ⟨u,huc,hue,huf⟩ := moving_lift Γ c l hl he (F ∘ k)
    (continuous_iff_continuousAt.mpr fun t => (hf (k t) (hW t)).comp hk.continuousAt)
    hK (fun t => by change F (H (0, b t)) = _; rw [h₀]; exact hm t)
    (fun t => by simp only [Function.comp_apply,k,hx])
  apply hu u huc hue
  intro t
  rw [huf]
  exact h₁ _ (hmem t)

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

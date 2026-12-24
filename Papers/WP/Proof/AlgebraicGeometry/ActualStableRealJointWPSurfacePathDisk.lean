import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathPlane

/-! Conformal coordinates for a centered universal disk over a chosen ordinary point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

variable (C : StableMarkedCurveFamily K₀ g (n + 1)) [Smooth C.prestable.projection]

local notation "M" F:max => Surface h₊ F
local notation "Y" F:max => retainedCurve hr F
local notation "U₀" => uniformizes hr
local notation "ρ₀" F:max => Classical.choose (U₀ (Y F))
local notation "Γ₀" F:max => linearGroup (markedImage (ρ₀ F))
local notation "R₀" F:max => develop hr U₀ (Y F)

local notation "T₀" F:max => UpperHalfPlane.toSL2R (centreLift hr F)

open WP.Geometry.HyperbolicBoundary

def sheet : ℂ → M C := planar hr C ∘ diskLift (T₀ C)

theorem sheet_zero : sheet hr C 0 = marked h₊ 0 := by
  have he : diskLift (T₀ C) 0 = centreLift hr C := by
    have h : cayley UpperHalfPlane.I = 0 := by simp [cayley]
    unfold diskLift
    rw [← h, disk_source]
    exact UpperHalfPlane.toSL2R_smul_I _
  exact (congrArg (planar hr C) he).trans (centreLift_eq hr C)

theorem sheet_smooth {z : ℂ} (hz : z ∈ 𝔻₀) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (sheet hr C) z :=
  (planar_analytic hr C _).comp z (diskLift_smooth _ hz)

theorem sheet_inj {z : ℂ} (hz : z ∈ 𝔻₀) :
    ∃ U ∈ 𝓝 z, InjOn (sheet hr C) U := by
  obtain ⟨e,he,he'⟩ := projection_local (deckGroup hr C) (diskLift (T₀ C) z)
  have h := (diskLift_smooth (T₀ C) hz).continuousAt.eventually
    (e.open_source.eventually_mem he)
  refine ⟨_,inter_mem (isOpen_ball.mem_nhds hz) h,?_⟩
  intro a ha b hb hab
  have hw := (filled hr C).injective hab
  rw [he'] at hw
  have hu := e.injOn ha.2 hb.2 hw
  rw [← diskRead_lift (T₀ C) ha.1, ← diskRead_lift (T₀ C) hb.1, hu]

variable (D : Disk C.prestable.projection)

theorem sheet_regular {z : ℂ} (hz : z ∈ 𝔻₀)
    (h : sheet hr C z ∈ (diskChart h₊ C D).source) :
    let f := coordinate h₊ (C := C) D ∘ sheet hr C
    AnalyticAt ℂ f z ∧ deriv f z ≠ 0 := by
  let e := diskChart h₊ C D
  let f := coordinate h₊ (C := C) D ∘ sheet hr C
  have he : e ∈ maximalAtlas 𝓘(ℂ) ∞ (M C) := subset_maximalAtlas (in_atlas h₊ C D)
  let U := 𝔻₀ ∩ (sheet hr C) ⁻¹' e.source
  have hs : U ∈ 𝓝 z := inter_mem (isOpen_ball.mem_nhds hz)
    ((sheet_smooth hr C hz).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds h))
  have hd : DifferentiableOn ℂ f U := by
    intro v hv
    have hm := (contMDiffAt_of_mem_maximalAtlas he hv.2).comp v (sheet_smooth hr C hv.1)
    exact ((contMDiffAt_iff_contDiffAt.mp hm).differentiableAt (by simp)).differentiableWithinAt
  have ha := hd.analyticAt hs
  obtain ⟨V,hv,hi⟩ := sheet_inj hr C hz
  exact ⟨ha,Uniformization.deriv_ne_zero_of_injOn ha (inter_mem hs hv)
    (fun _ h₁ _ h₂ hab => hi h₁.2 h₂.2 (e.injOn h₁.1.2 h₂.1.2 hab))⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

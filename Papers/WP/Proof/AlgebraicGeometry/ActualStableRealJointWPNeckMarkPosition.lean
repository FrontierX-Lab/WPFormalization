import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkEquiv

/-! Realize the old position of the extra mark in the analytic surface atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

set_option maxHeartbeats 670000 in
-- Keep the disk coordinate and the geometric pullback of the section together.
theorem mark_position (hx : x ∈ U₀) (u : A (m₀ x) ⟶ C) (a : ℂ → V)
    (ha : AnalyticAt ℂ a 0) (h₀ : a 0 = x) (hd : deriv a 0 ≠ 0)
    (hb : m₀ ∘ a =ᶠ[𝓝 0] fun _ => m₀ x) :
    ∃ (φ : ℂ → Surface hr C) (U : Set ℂ), U ∈ 𝓝 0 ∧ InjOn φ U ∧
      (∀ w ∈ U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ w) ∧
      ∀ w ∈ U, ∃ (hw : a w ∈ U₀) (he : m₀ (a w) = m₀ x),
        (F).atPoint i hw he u = (φ w).point := by
  let B := (F).fixed i hx u
  obtain ⟨D,z,hz,he⟩ := covered hr C ⟨B.point,B.section_eq⟩
  obtain ⟨f,hf,hf₀,hf',h⟩ := (F).position_disk hr (Collision.dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr)) i hx u a ha h₀ hd hb D.j D.A
    (D.inside z (ball_subset_closedBall hz)) he
  let g := fun w => f w - D.c
  have hg : AnalyticAt ℂ g 0 := hf.sub analyticAt_const
  have hgz : g 0 = z := by
    change f 0 - D.c = z
    rw [show f 0 = D.c + z from hf₀,add_sub_cancel_left]
  let b := HasStrictDerivAt.localInverse f (deriv f 0) 0 hf.hasStrictDerivAt hf'
  have hfirst : ∀ᶠ w in 𝓝 0, b (f w) = w := hf.hasStrictDerivAt.eventually_left_inverse hf'
  have hu : ∀ᶠ w in 𝓝 0, g w ∈ ball (0 : ℂ) D.r :=
    hg.continuousAt.eventually (isOpen_ball.eventually_mem (hgz.symm ▸ hz))
  let e := diskChart hr C D
  let _ := analytic_manifold hr C
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Surface hr C) :=
    IsManifold.subset_maximalAtlas (in_atlas hr C D)
  refine ⟨e.symm ∘ g,_,hfirst.and (hu.and (hg.eventually_analyticAt.and h)),?_,?_,?_⟩
  · intro v hv w hw hE
    have h₀ : g v = g w := e.symm.injOn hv.2.1 hw.2.1 hE
    exact hv.1.symm.trans ((congrArg b (sub_left_inj.mp h₀)).trans hw.1)
  · intro w hw
    exact (contMDiffAt_symm_of_mem_maximalAtlas hm hw.2.1).comp w
      hw.2.2.1.contDiffAt.contMDiffAt
  intro w hw
  obtain ⟨_,hw',he',hp⟩ := hw.2.2.2
  refine ⟨hw',he',hp.trans ?_⟩
  change _ = (parametrization hr D (g w)).point
  rw [param_point hr D hw.2.1]
  change _ = D.A.point (fun _ => D.c + (f w - D.c)) ≫ D.j
  simp only [add_sub_cancel]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

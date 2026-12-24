import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPosition

/-! The inverse section coordinate and the actual forgotten point share a single analytic disk. -/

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

def overPoint {x y : V} (hy : y ∈ U₀) (he : m₀ y = m₀ x) (u : A (m₀ x) ⟶ C) : Lift hr C :=
  (F).fixed i hy (eqToHom (congrArg (A) he) ≫ u)

set_option maxHeartbeats 830000 in
-- Read the inverse chart in the old curve and the original collision line at once.
theorem mark_window (hx : x ∈ U₀) (u : A (m₀ x) ⟶ C) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection) :
    ∃ (a : ℂ → V) (φ : ℂ → Surface hr C) (U : Set ℂ), U ∈ 𝓝 0 ∧
      a 0 = x ∧ (∀ w, a w ∈ U₀) ∧ φ 0 = Surface.marked hr t ∧ InjOn φ U ∧
      ∀ w ∈ U, AnalyticAt ℂ a w ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ w ∧
        (sectionAt hr t).coord i ((R₀).symm (a w)) = w ∧
        ∃ (hw : a w ∈ U₀) (he : m₀ (a w) = m₀ x), (overPoint hr i hw he u).point = (φ w).point := by
  change (F).density i t ((R₀) ((R₀).symm x)) = 0 at hz
  rw [ContinuousLinearEquiv.apply_symm_apply] at hz
  have hc := ((F).zero_iff hr i t hx).mp hz
  have hrk := (F).rank_smooth hr (atlas hr) (atlas h₁) i hx hs
  obtain ⟨a,_,ha,h₀,hm,hb,hd,_⟩ :=
    (F).collision_disk hr (Collision.dimension_succ hr) (atlas hr) (atlas h₁) i hx t u hc hrk
  have hN : deriv a 0 ≠ 0 := by
    intro h
    have hf := (F).analytic_density i t (a 0) (hm 0)
    have he := (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ha.differentiableAt.hasDerivAt).deriv
    rw [hd.deriv_eq,deriv_id,h,map_zero] at he
    exact one_ne_zero he
  obtain ⟨φ,U,hU,hi,hφ,he⟩ := mark_position hr i hx u a ha h₀ hN hb
  have ht : φ 0 = Surface.marked hr t := by
    obtain ⟨hw,h',hp⟩ := he 0 (mem_of_mem_nhds hU)
    apply Surface.ext
    rw [← hp]
    exact (((F).fixed i hw _).point_eq_iff t).mpr (h₀.symm ▸ hc :
      Projection.collides (Clutch.Contract.stableSystem hr) (Q) i t (a 0))
  refine ⟨a,φ,_,(show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ U from hU).and
    (ha.eventually_analyticAt.and hd),
    h₀,hm,ht,fun _ h _ h' => hi h.1 h'.1,fun w hw => ⟨hw.2.1,hφ w hw.1,?_,he w hw.1⟩⟩
  change (F).density i t ((R₀) ((R₀).symm (a w))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hw.2.2

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

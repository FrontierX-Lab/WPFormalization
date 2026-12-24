import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkFactor

/-! The winding of the collision section is exactly that of the prescribed node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale Forget Forget.Fibre Pieces Clutch.Contract
open Collision (stable_succ)
open WP.Geometry.Prestable

attribute [local instance] finiteType PointedPrestableFamily.lfp

variable {g n : ℕ} (hr : 2 < 2 * g + n)
    (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "Q" => source hr
local notation "D₀" => Projection.model (stableSystem hr) (source hr) i
local notation "G" => StableMarkedFamilyOver.family (Pieces.family (source hr) i)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "j₁" => complexify (WP.dimension g (n + 1))

open Smoothing Physical.Poincare
local notation "V" => Model (WP.dimension g (n + 1))



open Surface.Sphere.Monodromy

theorem node_turn (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (p : Point (G).prestable.curve) (hp : p o ∉ (G).prestable.projection.smoothLocus)
    (he : p ≫ (D₀).c = (Q i).coordinates.point x ≫ (D₀).old.prestable.marks t) :
    ∃ (M : Sheet.ModelAt (G) p) (U : Set V), U ∈ 𝓝 x ∧
      ∀ γ : Circle → V, Continuous γ → (∀ z, γ z ∈ U) →
        (∀ z, (sectionAt hr t).coord i ((j₁).symm (γ z)) ≠ 0) →
        let f z := (sectionAt hr t).coord i ((j₁).symm (γ z))
        let g z := M.pair.parameter ((Q i).coordinates.point (γ z))
        ∃ (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
          (hg : Continuous g) (hm : ∀ z, g z ≠ 0), turn f hf hn = turn g hg hm := by
  obtain ⟨M,u,hu,hn,h⟩ := node_factor hr i hx t p hp he
  let f : V → ℂ := fun y => (sectionAt hr t).coord i ((j₁).symm y)
  let g : V → ℂ := fun y => M.pair.parameter ((Q i).coordinates.point y)
  have hf : AnalyticAt ℂ f x := by
    have he' : f = (forget hr).density i t := funext fun y =>
      congrArg ((forget hr).density i t) ((j₁).apply_symm_apply y)
    rw [he']
    exact (forget hr).analytic_density i t x hx
  have hg : AnalyticAt ℂ g x := by
    apply (hf.div hu hn).congr
    filter_upwards [h,hu.continuousAt.eventually_ne hn] with y hy hy'
    exact (div_eq_iff hy').mpr hy
  let U : Set V := {y | f y = g y * u y ∧ ‖u y - u x‖ < ‖u x‖ ∧
    AnalyticAt ℂ f y ∧ AnalyticAt ℂ g y}
  have hU : U ∈ 𝓝 x := by
    have he' : ∀ᶠ y in 𝓝 x, ‖u y - u x‖ < ‖u x‖ :=
      (hu.continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simpa using norm_pos_iff.mpr hn))
    exact h.and (he'.and (hf.eventually_analyticAt.and hg.eventually_analyticAt))
  refine ⟨M,U,hU,?_⟩
  intro γ hc hγ hne
  have cf : Continuous (f ∘ γ) := continuous_iff_continuousAt.mpr fun z =>
    (hγ z).2.2.1.continuousAt.comp hc.continuousAt
  have cg : Continuous (g ∘ γ) := continuous_iff_continuousAt.mpr fun z =>
    (hγ z).2.2.2.continuousAt.comp hc.continuousAt
  have hm (z) : (g ∘ γ) z ≠ 0 := fun h₀ => hne z ((hγ z).1.trans
    (mul_eq_zero_of_left h₀ (u (γ z))))
  refine ⟨cf,hne,cg,hm,?_⟩
  refine Eq.trans ?_ (turn_scale cg hm hn)
  symm
  apply turn_near
  intro z
  change ‖f (γ z) - g (γ z) * u x‖ < ‖g (γ z) * u x‖
  rw [(hγ z).1,← mul_sub,norm_mul,norm_mul]
  exact mul_lt_mul_of_pos_left (hγ z).2.1 (norm_pos_iff.mpr (hm z))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

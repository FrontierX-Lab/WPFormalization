import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMeromorphic

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

theorem algebraic_parts (x : M) :
    ∃ W : C.prestable.curve.Opens, site x ∈ W ∧ W ⊔ away x = ⊤ ∧
    ∀ f : M → ℂ, Mer f x → ∃ d : Γ(X,W ⊓ away x), Extends (f - readSection d) x := by
  obtain ⟨D,hD⟩ := covered hr C x
  let E := diskChart hr C D
  obtain ⟨W,hw,hcov,h₁,h₂⟩ := extend_puncture x (centered_open D hD)
  obtain ⟨r,hr'⟩ := reciprocal (hr := hr) (centered D x) h₁
  refine ⟨W,hw,hcov,fun f hf => ?_⟩
  obtain ⟨p,a,ha,he⟩ := principal (hf D hD)
  obtain ⟨d,hd⟩ := polynomial_read (hr := hr) r p
  refine ⟨d,a ∘ E,(hol_iff D hD).mpr ?_,?_⟩
  · apply ha.congr
    filter_upwards [E.open_target.eventually_mem (E.map_source hD)] with z hz
    exact congrArg a (E.right_inv hz).symm
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (E.open_source.mem_nhds hD)] with y hn hy
    have hm : site y ∈ W ⊓ away x :=
      ⟨h₂ (centered_mem D hD hy hn),away_iff.mpr hn⟩
    have hv := he (E y) (fun h => hn (E.injOn hy hD h))
    rw [Function.comp_apply,E.left_inv hy] at hv
    rw [Pi.sub_apply,hd y hm,hr' y hm,centered_value D x hy,hv,add_sub_cancel_right]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizePuncture
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizePrincipal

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

def Mer (f : M → ℂ) (x : M) : Prop :=
  ∀ D : Disk C.prestable.projection, x ∈ (diskChart hr C D).source →
    MeromorphicAt (f ∘ (diskChart hr C D).symm) (diskChart hr C D x)

def Extends (f : M → ℂ) (x : M) : Prop :=
  ∃ a : M → ℂ, Hol a x ∧ f =ᶠ[𝓝[≠] x] a

theorem Mer.mul (hf : Mer f x) (hg : Mer g₁ x) : Mer (f * g₁) x :=
  fun D hD => (hf D hD).mul (hg D hD)

theorem Mer.of_quotient (a b : M → ℂ) (ha : Hol a x) (hb : Hol b x)
    (he : f =ᶠ[𝓝[≠] x] a / b) : Mer f x := by
  intro D hD
  let E := diskChart hr C D
  have hu := ((hol_iff D hD).mp ha).meromorphicAt.div ((hol_iff D hD).mp hb).meromorphicAt
  apply hu.congr
  have ht : Tendsto E.symm (𝓝[≠] (E x)) (𝓝[≠] x) := by
    have hc := E.symm.continuousAt (E.map_source hD)
    rw [ContinuousAt,E.left_inv hD] at hc
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (E.open_target.mem_nhds (E.map_source hD))] with z hz ht
    exact fun h => hz ((E.right_inv ht).symm.trans (congrArg E h))
  exact ht.eventually he.symm

theorem Extends.congr (hf : Extends f x) (h : g₁ =ᶠ[𝓝[≠] x] f) : Extends g₁ x := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨a,ha,h.trans he⟩

theorem Hol.extendsAt (h : Hol f x) : Extends f x := ⟨f,h,.rfl⟩

theorem Extends.sub (hf : Extends f x) (hg : Extends g₁ x) : Extends (f - g₁) x := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨a - b,ha.sub hb,he.sub hb'⟩

omit [Smooth C.prestable.projection] in
theorem polynomial_read (r : Γ(X,U)) (p : Polynomial ℂ) :
    ∃ t : Γ(X,U), ∀ y : M, site y ∈ U → readSection t y = p.eval (readSection r y) := by
  let _ := actualOpenGroundAlgebra q U
  refine ⟨Polynomial.aeval r p,fun y hy => ?_⟩
  let a := actualMarkedOpenEvaluationAlgHom q y.point y.ground U (in_open.mp hy)
  rw [readSection,readSection,dite_eq_left (in_open.mp hy),dite_eq_left (in_open.mp hy)]
  change a (Polynomial.aeval r p) = p.eval (a r)
  rw [← Polynomial.aeval_algHom_apply]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

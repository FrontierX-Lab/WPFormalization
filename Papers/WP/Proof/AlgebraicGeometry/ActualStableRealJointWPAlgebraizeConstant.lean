import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeSums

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

theorem global_constant (hf : ∀ y, Hol f y) : ∃ c, ∀ y, f y = c := by
  let _ := Surface.connected hr C
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  obtain ⟨x,_,hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  let B := {y | f y = f x}
  have hB : IsClopen B := by
    refine ⟨isClosed_eq hc continuous_const,isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    obtain ⟨D,hd⟩ := covered hr C y
    let E := diskChart hr C D
    have ha := (hol_iff D hd).mp (hf y)
    have hm : IsLocalMax (norm ∘ (f ∘ E.symm)) (E y) := by
      filter_upwards with z
      change ‖f (E.symm z)‖ ≤ ‖f (E.symm (E y))‖
      rw [E.left_inv hd,show f y = f x from hy]
      exact hmax (Set.mem_univ _)
    have hj := Complex.eventually_eq_of_isLocalMax_norm
      (ha.eventually_analyticAt.mono fun _ hv => hv.differentiableAt) hm
    filter_upwards [E.open_source.eventually_mem hd,(E.continuousAt hd).eventually hj]
      with z hz he
    change f (E.symm (E z)) = f (E.symm (E y)) at he
    rw [E.left_inv hz,E.left_inv hd] at he
    exact he.trans hy
  exact ⟨f x,fun y => isPreconnected_univ.subset_isClopen hB
    ⟨x,Set.mem_univ x,rfl⟩ (Set.mem_univ y)⟩

theorem off_finite {S : Set (M)} (hS : S.Finite) (x : M) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ S := by
  have ho := (hS.sdiff (t := {x})).isClosed.isOpen_compl
  have hx : x ∈ (S \ {x})ᶜ := by simp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)]
    with y hy hn
  exact fun h => hn ⟨h,hy⟩

theorem constant_off {S : Set (M)} (hS : S.Finite) (ho : ∀ y ∉ S, Hol f y)
    (hs : ∀ y ∈ S, Extends f y) : ∃ c, ∀ y ∉ S, f y = c := by
  classical
  have ht (y : M) : ∃ a, Hol a y ∧ f =ᶠ[𝓝[≠] y] a ∧ (y ∉ S → f y = a y) := by
    by_cases hy : y ∈ S
    · obtain ⟨a,ha,he⟩ := hs y hy
      exact ⟨a,ha,he,fun h => (h hy).elim⟩
    · exact ⟨f,ho y hy,.rfl,fun _ => rfl⟩
  choose a ha he ht' using ht
  obtain ⟨c,hc⟩ := global_constant (f := fun y => a y y) (fun y => by
    apply (ha y).congr_of_eventuallyEq
    refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ rfl
    filter_upwards [off_finite hS y,he y] with z hz hez
    exact (ht' z hz).symm.trans hez)
  exact ⟨c,fun y hy => (ht' y hy).trans (hc y)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

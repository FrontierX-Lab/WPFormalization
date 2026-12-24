import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCenter
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransverse

/-! A unique transverse representative of each collision on the actual plane cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System

variable (S : System F C) (i j : Fin S.size)

variable [Smooth C.prestable.projection] (R : Q.Pairs)

theorem param (z : ℂ) : complexify e ((S.charts R).param i z) = (S.patch i).a z :=
  (complexify e).apply_symm_apply _

omit [Smooth C.prestable.projection] in
theorem supported {z : ℂ} (h : z ∈ tsupport (S.cover.weight i i)) :
    z ∈ ball (0 : ℂ) (S.disk i).r :=
  ball_subset_ball (S.disk i).small_lt.le (S.weight_inner i h)

theorem simple (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z) (t : Fin n) :
    ∃ i, S.cover.weight i i =ᶠ[𝓝 (0 : ℂ)] 1 ∧
      AnalyticAt ℂ (complexify e ∘ (S.charts R).param i) 0 ∧
      Projection.collides (stableSystem hr) Q ((S.charts R).index i) t
        (complexify e ((S.charts R).param i 0)) ∧
      deriv (F.density ((S.charts R).index i) t ∘ (complexify e ∘ (S.charts R).param i)) 0 ≠ 0 ∧
      ∀ j z, z ∈ tsupport (S.cover.weight j j) →
        Projection.collides (stableSystem hr) Q ((S.charts R).index j) t
          (complexify e ((S.charts R).param j z)) → j = i ∧ z = 0 := by
  obtain ⟨a,ha,h⟩ := S.centre t
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) (S.disk a).pos.le
  have hc := (S.collision_iff a h₀ t).mpr ha
  have hm : complexify e ∘ (S.charts R).param a = (S.patch a).a := funext (S.param a R)
  refine ⟨a,S.weight_one a ha,?_,?_,?_,?_⟩
  · rw [hm]
    exact (S.patch a).analytic _ h₀
  · rw [S.param]
    exact hc
  · rw [hm]
    exact S.density_regular a he hY hZ t hc
  intro j z hz h'
  rw [S.param] at h'
  have ht := ball_subset_closedBall (S.supported j hz)
  exact h j z ht ((S.collision_iff j ht t).mp h')

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

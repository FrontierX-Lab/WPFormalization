import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskParametrization

/-! The local partition has weight one at an isolated marking. -/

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

theorem weight_one {t : Fin n} (h : (S.disk i).point 0 = C.prestable.marks t) :
    S.weight i i =ᶠ[𝓝 (0 : ℂ)] 1 := by
  let _ := C.prestable.proper
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, j ≠ i → S.weight i j z = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hx : ∀ y ∈ closedBall (0 : ℂ) (S.disk j).bump.rOut,
        (S.disk i).point 0 ≠ (S.disk j).point y := by
      intro y hy he
      have hz := ball_subset_closedBall (ball_subset_ball (S.disk j).small_lt.le
        ((S.disk j).half_small hy))
      have h₀ := (S.patch j).isolated y hz t (he.symm.trans h)
      subst y
      exact hj (S.distinct he.symm)
    filter_upwards [(S.disk i).cutoff_avoid (S.disk j) (mem_ball_self (S.disk i).pos) hx]
      with z hz _
    rw [weight,show (S.disk j).cutoff ((S.disk i).point z) = 0 from hz,zero_div,mul_zero]
  filter_upwards [ht,ball_mem_nhds (0 : ℂ) (S.disk i).small.pos] with z hz hz'
  have hl := ball_subset_ball (S.disk i).small_lt.le hz'
  have hp := S.total_pos ((S.disk i).ground_eq (ball_subset_closedBall hl))
  have hu : ∑ j, S.weight i j z = 1 := by
    simp only [S.weight_at i _ hz',← Finset.sum_div]
    exact div_self hp.ne'
  rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)] at hu
  exact hu

theorem collision_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (S.disk i).r) (t : Fin n) :
    Projection.collides (stableSystem hr) Q (S.patch i).i t ((S.patch i).a z) ↔
      (S.disk i).point z = C.prestable.marks t := by
  let A := S.patch i
  let u := eqToHom (congrArg (P.curve (F.onIndex A.i)) (A.projects z hz)) ≫ A.u
  change _ ↔ A.disk.point z = _
  rw [← A.position z hz]
  exact ((F.fixed A.i (A.lands z) u).point_eq_iff t).symm

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

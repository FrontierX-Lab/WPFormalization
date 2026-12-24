import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskWeights
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneParametrization

/-! The coordinate disks and the normalized partition form an actual plane cover. -/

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

open Pieces.Moving.FibreIntegral.Plane

theorem weight_unity (z : ℂ) (hz : z ∈ tsupport (S.weight i i)) :
    (∑ j, S.weight i j) =ᶠ[𝓝 z] 1 := by
  filter_upwards [isOpen_ball.eventually_mem (S.weight_inner i hz)] with x hx
  have hi := ball_subset_ball (S.disk i).small_lt.le hx
  have hp := S.total_pos ((S.disk i).ground_eq (ball_subset_closedBall hi))
  rw [Finset.sum_apply]
  simp only [S.weight_at i _ hx,← Finset.sum_div]
  exact div_self hp.ne'

theorem weight_in {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r)
    (h : z ∈ tsupport (S.weight i j)) :
    z ∈ (S.disk i).small.overlap (S.disk j).small := by
  let _ := C.prestable.proper
  have hi := ball_subset_ball (S.disk i).small_lt.le hz
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ : z ∉ tsupport (S.weight i j)) h
  have hp := (S.disk i).cutoff_avoid (S.disk j) hi (fun t ht he =>
    hn ⟨hz,t,(S.disk j).half_small ht,he⟩)
  filter_upwards [hp] with y hy
  rw [weight,show (S.disk j).cutoff ((S.disk i).point y) = 0 from hy,zero_div,mul_zero]
  rfl

theorem weight_change {z : ℂ} (h : z ∈ (S.disk i).small.overlap (S.disk j).small) :
    S.weight i j z = S.weight j j ((S.disk i).small.transfer (S.disk j).small z) ∧
    S.weight i i z = S.weight j i ((S.disk i).small.transfer (S.disk j).small z) := by
  obtain ⟨ht,he⟩ := (S.disk i).small.moves (S.disk j).small h
  change (S.disk i).point z = (S.disk j).point _ at he
  rw [S.weight_at i j h.1,S.weight_at i i h.1,S.weight_at j j ht,S.weight_at j i ht,he]
  exact ⟨rfl,rfl⟩

def cover : Cover (Fin S.size) where
  weight := S.weight
  smooth := S.weight_smooth
  compact := S.weight_compact
  unity := S.weight_unity
  change i j := (S.disk i).small.change (S.disk j).small
  holomorphic i j _ h := ((S.disk i).small.transfer_analytic (S.disk j).small h).differentiableAt
  left i j _ h := S.weight_in i j (S.weight_inner i h.1) h.2
  right i j _ h := S.weight_in j i (S.weight_inner j h.1) h.2
  move i j _ h := S.weight_change i j h

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

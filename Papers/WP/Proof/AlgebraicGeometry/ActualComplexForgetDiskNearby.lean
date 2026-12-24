import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTube
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFamilyCover

/-! Every point on a nearby fibre has an inner disk with positive diagonal weight. -/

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

variable {j : Index Y} {x : Model d} (S : System F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "U" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "D" i => Patch.disk (S.patch i)

local notation "T" => motion S R hx he hY hZ

theorem central_positive (i : Fin S.size) {z : ℂ} (hz : z ∈ ball (0 : ℂ) ((D i).r / 4)) :
    0 < (T).weight i i (x, z) := by
  have h : z ∈ ball (0 : ℂ) (D i).small.r :=
    (D i).half_small (ball_subset_closedBall (ball_subset_ball (D i).bump.rIn_lt_rOut.le hz))
  have hr := ball_subset_ball (D i).small_lt.le h
  rw [(T).at_centre,S.weight_at i i h,(S.disk i).cutoff_point hr,
    (S.disk i).bump.one_of_mem_closedBall (ball_subset_closedBall hz)]
  exact div_pos zero_lt_one (S.total_pos ((S.disk i).ground_eq (ball_subset_closedBall hr)))

theorem nearby_disks :
    ∀ᶠ y in 𝓝 x, ∀ t : Rational ((P.family j).family.prestable.projection ≫ (P.family j).ground),
      t.val ≫ (P.family j).family.prestable.projection = (P j).coordinates.point y →
      ∃ i, ∃ z ∈ ball (0 : ℂ) ((D i).r / 4), (U i) (y, z) = t.val ∧
        0 < (T).weight i i (y, z) ∧ (∑ l, (T).weight i l (y, z)) = 1 := by
  apply S.family_tube R hx he hY hZ (fun y t =>
    ∃ i, ∃ z ∈ ball (0 : ℂ) ((D i).r / 4), (U i) (y, z) = t ∧
      0 < (T).weight i i (y, z) ∧ (∑ l, (T).weight i l (y, z)) = 1)
  intro i z hz
  have hp := S.central_positive R hx he hY hZ i hz
  have hh : (x, z) ∈ tsupport ((T).weight i i) := subset_tsupport _ hp.ne'
  filter_upwards [(continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hz),
    ((T).smooth i i).continuous.continuousAt.eventually (Ioi_mem_nhds hp),
    (T).unity i hh] with w hw h₁ h₂
  refine ⟨i,w.2,hw,rfl,h₁,?_⟩
  rw [← Finset.sum_apply]
  exact h₂

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

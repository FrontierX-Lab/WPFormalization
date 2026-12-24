import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCutoff

/-! A smooth partition on each disk, normalized by the finite covering. -/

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

abbrev disk := (S.patch i).disk

def total (x : Point C.prestable.curve) : ℝ := ∑ j, (S.disk j).cutoff x

def weight (z : ℂ) : ℝ :=
  (S.disk i).pad z * ((S.disk j).cutoff ((S.disk i).point z) /
    S.total ((S.disk i).point z))

theorem total_pos {x : Point C.prestable.curve} (hx : x ≫ C.prestable.projection = 𝟙 _) :
    0 < S.total x := by
  obtain ⟨j,z,hz,he⟩ := S.covers ⟨x,hx⟩
  let D := S.disk j
  have hm : D.cutoff x = 1 := by
    rw [← show D.point z = x from he,D.cutoff_point]
    · exact D.bump.one_of_mem_closedBall (ball_subset_closedBall hz)
    exact ball_subset_ball (div_le_self D.pos.le (by norm_num : (1 : ℝ) ≤ 4)) hz
  exact Finset.sum_pos' (fun t _ => (S.disk t).cutoff_nonneg x)
    ⟨j,Finset.mem_univ _,hm.symm ▸ zero_lt_one⟩

theorem weight_at {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) :
    S.weight i j z = (S.disk j).cutoff ((S.disk i).point z) / S.total ((S.disk i).point z) := by
  rw [weight,(S.disk i).pad.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]

theorem weight_smooth : ContDiff ℝ ∞ (S.weight i j) := by
  let _ := C.prestable.proper
  let D := S.disk i
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ ball (0 : ℂ) D.r
  · have hd : ContDiffAt ℝ ∞ (S.total ∘ D.point) z :=
      ContDiffAt.sum (s := Finset.univ) (f := fun t => (S.disk t).cutoff ∘ D.point)
        fun t _ => D.cutoff_smooth (S.disk t) h
    exact D.pad.contDiff.contDiffAt.mul ((D.cutoff_smooth (S.disk j) h).div hd
      (S.total_pos (D.ground_eq (ball_subset_closedBall h))).ne')
  have hm : z ∉ tsupport D.pad := by
    rw [D.pad.tsupport_eq]
    exact fun hz => h (closedBall_subset_ball D.pad_lt hz)
  apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with w hw
  rw [weight,show (S.disk i).pad w = 0 from hw,zero_mul]

theorem weight_support : tsupport (S.weight i i) ⊆ closedBall (0 : ℂ) (S.disk i).bump.rOut := by
  let D := S.disk i
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  change S.weight i i z ≠ 0 at hz
  have hp := left_ne_zero_of_mul hz
  have h : z ∈ ball (0 : ℂ) D.r := ball_subset_ball D.pad_lt.le
    (D.pad.support_eq ▸ (show z ∈ Function.support D.pad from hp))
  have hc : D.cutoff (D.point z) ≠ 0 := (div_ne_zero_iff.mp (right_ne_zero_of_mul hz)).1
  rw [D.cutoff_point h] at hc
  exact ball_subset_closedBall (D.bump.support_eq ▸ (show z ∈ Function.support D.bump from hc))

theorem weight_inner : tsupport (S.weight i i) ⊆ ball (0 : ℂ) (S.disk i).small.r :=
  (S.weight_support i).trans (S.disk i).half_small

theorem weight_compact : HasCompactSupport (S.weight i i) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (S.weight_support i)

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

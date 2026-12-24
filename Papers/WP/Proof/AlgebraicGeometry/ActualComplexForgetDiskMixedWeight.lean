import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCover
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityShrink

/-! Weights of one isolating system pulled back along an arbitrary disk of the same fibre. -/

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

variable (S : System F C) (D : Disk C.prestable.projection) (j : Fin S.size)

def externalWeight (z : ℂ) : ℝ :=
  D.pad z * ((S.disk j).cutoff (D.point z) / S.total (D.point z))

theorem external_at {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.small.r) :
    S.externalWeight D j z = (S.disk j).cutoff (D.point z) / S.total (D.point z) := by
  rw [externalWeight,D.pad.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]

theorem external_smooth : ContDiff ℝ ∞ (S.externalWeight D j) := by
  let _ := C.prestable.proper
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
  rw [externalWeight,show D.pad w = 0 from hw,zero_mul]

theorem external_sum (z : ℂ) (hz : z ∈ ball (0 : ℂ) D.small.r) :
    ∑ j, S.externalWeight D j z = 1 := by
  have hi := ball_subset_ball D.small_lt.le hz
  have hp := S.total_pos (D.ground_eq (ball_subset_closedBall hi))
  simp only [S.external_at D _ hz,← Finset.sum_div]
  exact div_self hp.ne'

theorem external_in {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.small.r)
    (h : S.externalWeight D j z ≠ 0) : z ∈ D.small.overlap (S.disk j).small := by
  have hc := (div_ne_zero_iff.mp (right_ne_zero_of_mul h)).1
  obtain ⟨t,ht,he⟩ := (S.disk j).cutoff_support hc
  exact ⟨hz,t,(S.disk j).half_small ht,he.symm⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

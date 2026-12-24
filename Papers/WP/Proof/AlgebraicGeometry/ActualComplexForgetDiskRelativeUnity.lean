import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskRelativeSupport

/-! Normalization on the inner disks and restriction to the original fibre. -/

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


open Pieces.Moving.FibreIntegral Set
variable (S : System F C) (i j : Fin S.size)

local notation "D" => disk S i
local notation "B" => disk S j


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] E) (x : E)


namespace Motion

variable {S J x} (T : S.Motion J x)

variable [FiniteDimensional ℝ E]

theorem at_centre (z : ℂ) : T.weight i j (x,z) = S.weight i j z := by
  rw [weight,System.weight]
  by_cases hz : z ∈ closedBall (0 : ℂ) (D).pad.rOut
  · rw [((T.extension i j).choose_spec.2.2 z hz).eq_of_nhds,ratio,
      T.cutoff_value i j hz,T.total_value i hz]
  have hv : z ∉ tsupport (D).pad := by rw [(D).pad.tsupport_eq]; exact hz
  have he : (D).pad z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hv).eq_of_nhds
  simp only [he,zero_mul]

theorem on_small {z : ℂ} (h : z ∈ ball (0 : ℂ) (D).small.r) :
    T.weight i j =ᶠ[𝓝 (x,z)] T.ratio i j := by
  have hp := ball_subset_closedBall (ball_subset_ball (D).pad.rIn_lt_rOut.le h)
  filter_upwards [(T.extension i j).choose_spec.2.2 z hp,
    (continuous_snd.tendsto (x,z)).eventually (isOpen_ball.eventually_mem h)] with p he ht
  rw [weight,he,(D).pad.one_of_mem_closedBall (ball_subset_closedBall ht),one_mul]

theorem unity {z : ℂ} (h : (x, z) ∈ tsupport (T.weight i i)) :
    (∑ j, T.weight i j) =ᶠ[𝓝 (x,z)] 1 := by
  have hi := T.inner i h
  filter_upwards [eventually_all.mpr (fun j => T.on_small i j hi),
    T.total_nonzero i (T.within_pad i i h)] with p hp hn
  rw [Finset.sum_apply]
  simp only [hp,ratio,← Finset.sum_div]
  exact div_self hn
end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

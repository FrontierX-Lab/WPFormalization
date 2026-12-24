import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskBump

/-! The cutoffs on two disks agree as germs on the moving overlap. -/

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


theorem cutoff_transport (l : Fin S.size) {z : ℂ}
    (hz : z ∈ (D).small.overlap (B).small) :
    T.cutoff i l =ᶠ[𝓝 (x,z)] T.cutoff j l ∘ (T.shift i j).F := by
  let t := (D).transfer B z
  have h := (expand i j hz).1
  have ht : t ∈ ball (0 : ℂ) (B).small.r := by
    rw [show t = _ from (expand i j hz).2]
    exact ((D).small.moves (B).small hz).1
  have he : (D).point z = (B).point t := ((D).moves B h).2
  have hc : Tendsto (T.shift i j).F (𝓝 (x,z)) (𝓝 (x,t)) := by
    rw [show (x,t) = _ from (T.shift_at i j h).symm]
    exact ((T.shift i j).smooth z (by rw [T.central]; exact h)).self_of_nhds.continuousAt
  have hm : S.margin i l z ↔ S.margin j l t := by
    unfold margin
    rw [he]
  by_cases ha : S.margin i l z
  · have hi : z ∈ S.band i l :=
      ⟨ball_subset_closedBall (ball_subset_ball (D).pad.rIn_lt_rOut.le hz.1),ha⟩
    have hj : t ∈ S.band j l :=
      ⟨ball_subset_closedBall (ball_subset_ball (B).pad.rIn_lt_rOut.le ht),hm.mp ha⟩
    refine (T.active i l hi).trans (EventuallyEq.trans ?_
      ((T.active j l hj).comp_tendsto hc).symm)
    filter_upwards [T.cocycle i j l z h (S.band_inside i l hi)] with p hp
    dsimp only [Function.comp_apply] at hp ⊢
    rw [hp]
  exact (T.inactive i l ha).trans ((T.inactive j l (mt hm.mpr ha)).comp_tendsto hc).symm

end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskBump

/-! Smoothness near the protected disk and exact specialization to the central fibre. -/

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


theorem cutoff_value {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (D).pad.rOut) :
    T.cutoff i j (x,z) = (B).cutoff ((D).point z) := by
  by_cases h : S.margin i j z
  · have hd := S.band_inside i j ⟨hz,h⟩
    obtain ⟨ht,he⟩ := (D).moves B hd
    rw [(T.active i j ⟨hz,h⟩).self_of_nhds]
    dsimp only
    rw [T.shift_at i j hd,he,(B).cutoff_point ht]
  rw [(T.inactive i j h).self_of_nhds]
  exact (show (B).cutoff ((D).point z) = 0 from
    Classical.byContradiction fun hh => by
      obtain ⟨t,ht,he⟩ := (B).cutoff_support hh
      exact h ⟨t,ht,he.symm⟩).symm

theorem cutoff_smooth {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (D).pad.rOut) :
    ∀ᶠ p in 𝓝 (x,z), ContDiffAt ℝ ∞ (T.cutoff i j) p := by
  by_cases h : S.margin i j z
  · have hd := S.band_inside i j ⟨hz,h⟩
    have hm := (T.shift i j).smooth z (by rw [T.central]; exact hd)
    filter_upwards [hm] with y hy
    exact ((S.exists_trim i j).choose_spec.1.comp contDiff_snd).contDiffAt.mul
      ((B).bump.contDiff.contDiffAt.comp y hy.snd)
  filter_upwards [(T.inactive i j h).eventuallyEq_nhds] with y hy
  exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq hy

def total (p : E × ℂ) := ∑ j, T.cutoff i j p

theorem total_value {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (D).pad.rOut) :
    T.total i (x,z) = S.total ((D).point z) :=
  Finset.sum_congr rfl fun j _ => T.cutoff_value i j hz

theorem total_pos {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (D).pad.rOut) :
    0 < T.total i (x,z) := by
  rw [T.total_value i hz]
  exact S.total_pos ((D).ground_eq (ball_subset_closedBall (closedBall_subset_ball (D).pad_lt hz)))

end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

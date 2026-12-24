import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskBumpRegular

/-! Extend normalized relative weights smoothly across the unused part of the coordinate space. -/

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


theorem total_smooth {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (D).pad.rOut) :
    ∀ᶠ p in 𝓝 (x,z), ContDiffAt ℝ ∞ (T.total i) p := by
  filter_upwards [eventually_all.mpr (fun j => T.cutoff_smooth i j hz)] with y hy
  exact ContDiffAt.sum (f := T.cutoff i) fun j _ => hy j

theorem total_nonzero {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (D).pad.rOut) :
    ∀ᶠ p in 𝓝 (x,z), T.total i p ≠ 0 :=
  (T.total_smooth i hz).self_of_nhds.continuousAt.eventually_ne (T.total_pos i hz).ne'

variable [FiniteDimensional ℝ E]

def ratio (p : E × ℂ) := T.cutoff i j p / T.total i p

theorem extension :
    ∃ f : E × ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ z ∈ closedBall (0 : ℂ) (D).pad.rOut, f =ᶠ[𝓝 (x,z)] T.ratio i j := by
  let K := ({x} : Set E) ×ˢ closedBall (0 : ℂ) (D).pad.rOut
  have hc : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have h : ∀ t ∈ K, ∀ᶠ p in 𝓝 t, ContDiffAt ℝ ∞ (T.ratio i j) p := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    obtain rfl : t = x := ht
    filter_upwards [T.cutoff_smooth i j hz,T.total_smooth i hz,T.total_nonzero i hz]
      with p hp hq hn
    exact hp.div hq hn
  obtain ⟨f,hf,hk,he⟩ := Relative.local_extension hc _ h
  exact ⟨f,hf,hk,fun z hz => he _ ⟨rfl,hz⟩⟩

def weight (p : E × ℂ) := (D).pad p.2 * (T.extension i j).choose p

theorem smooth : ContDiff ℝ ∞ (T.weight i j) :=
  ((D).pad.contDiff.comp contDiff_snd).mul (T.extension i j).choose_spec.1

theorem compact : HasCompactSupport (T.weight i j) := (T.extension i j).choose_spec.2.1.mul_left

end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

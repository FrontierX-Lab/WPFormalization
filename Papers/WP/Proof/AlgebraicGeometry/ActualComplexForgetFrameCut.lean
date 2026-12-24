import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameLog
/-! A scalar cutoff regularizes a logarithmic zero or pole. -/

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


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))

def Escapes (f : Model e → ℝ) (y : Model e) : Prop :=
  ∀ b : ℝ, ∀ᶠ z in 𝓝 y, f z = 0 ∨ b < ‖f z‖

variable {m} {i : Index Z} {f : Model e → ℝ} {y : Model e}

theorem Escapes.cut {φ : ℝ → ℝ} (h : Escapes f y) (hk : HasCompactSupport φ)
    (h₀ : φ 0 = 0) : φ ∘ f =ᶠ[𝓝 y] 0 := by
  obtain ⟨b,hb⟩ := hk.isBounded.subset_ball (0 : ℝ)
  filter_upwards [h b] with z hz
  rw [Function.comp_apply]
  rcases hz with hz | hz
  · rw [hz,h₀]
    rfl
  · by_contra hn
    exact hz.not_ge (mem_ball_zero_iff.mp (hb (subset_tsupport _ hn))).le

theorem smooth_cut {φ : ℝ → ℝ} (h : InFrame m i f y ∨ Escapes f y)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (h₀ : φ 0 = 0) :
    ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (φ ∘ f) z := by
  rcases h with h | h
  · exact h.near.mono fun z hz => hφ.contDiffAt.comp z hz.smooth
  filter_upwards [(h.cut hk h₀).eventually_nhds] with z hz
  exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq hz

theorem InFrame.chosen {φ : ℝ → ℝ} (h : InFrame m i f y)
    (he : φ =ᶠ[𝓝 (f y)] id) : InFrame m i (φ ∘ f) y := by
  have ha := he.comp_tendsto h.smooth.continuousAt.tendsto
  obtain ⟨hy,c,hc,hn,hg⟩ := h
  refine ⟨hy,c,hc,hn,?_⟩
  filter_upwards [ha,hg] with z hz hz'
  exact hz.trans hz'
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

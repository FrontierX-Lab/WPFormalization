import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCount
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleHomotopy

/-! An actual short twist has positive unit winding in a transverse local section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Drop.Cycles
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ h
local notation "P₀" => actualWPPeripheral g (n+1) h₁
local notation "R₀" => actualWPReference g (n+1) h₁
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)

local notation "π₀" => forgetMarking (P₀) 0
local notation "Q₀" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "S₀" t:max =>
  Set.ofPred (fun y : U₀ => pairMoment 0 (Fin.succ t) y < turnRadius ^ 2 / 2)


variable (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
local notation "hneq" => Ne.symm (Fin.succ_ne_zero t)

open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

include hs in
theorem local_winding {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {x : E} {f : E → ℂ} (hf : AnalyticAt ℂ f x)
    (h₀ : f x = 0) (hn : fderiv ℂ f x ≠ 0) (P : E → U₀)
    (hc : ∀ᶠ z in 𝓝 x, f z ≠ 0 → ContinuousAt P z ∧ P z ∈ S₀ t)
    (hm : ∀ W ∈ 𝓝 x, ∃ (b : Circle → E) (m : ℝ → X₀), Continuous b ∧
      (∀ z, b z ∈ W) ∧ (∃ hp he, turn (f ∘ b) hp he = 1) ∧
      Continuous m ∧ (∀ a, π₀ (m a) = P (b (circleParam a))) ∧ m 1 = (Q₀ t) 1 (m 0)) :
    ∃ U ∈ 𝓝 x, ∀ (w : ℝ → E) (k : ℝ) (r : X₀), Continuous w → Function.Periodic w k →
      (∀ a, w a ∈ U ∧ f (w a) ≠ 0 ∧ P (w a) = π₀ ((Q₀ t) a r)) →
      ∃ H : ℝ → ℂ, Continuous H ∧ (∀ a, Complex.exp (H a) = f (w a)) ∧
        ∀ a, H (a + k) = H a + (k:ℂ) * Ω := by
  have hg : ∀ᶠ z in 𝓝 x, ContinuousAt f z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.continuousAt
  obtain ⟨U,hU,hu⟩ := local_homotopy hf h₀ hn hc
  obtain ⟨b,m,hb,hb',⟨hc₀,hn₀,hT⟩,hm',he,he'⟩ := hm _ (inter_mem hU hc)
  obtain ⟨G,hG,hG',hj⟩ := generator_log hc₀ hn₀ hT
  refine ⟨_,inter_mem hU hg,?_⟩
  intro w k r hw hp hw'
  have hf' : Continuous (f ∘ w) :=
    continuous_iff_continuousAt.mpr fun a => (hw' a).1.2.comp hw.continuousAt
  obtain ⟨H,d,hH,hH',hD⟩ := periodic_log hf' (fun a => (hw' a).2.1)
    (d := k) (fun a => congrArg f (hp a))
  have hb₀ : Function.Periodic (π₀ ∘ m) 1 := by
    intro a
    simp only [Function.comp_apply,he,param_period a]
  have hm₀ (a : ℝ) : π₀ (m a) ∈ S₀ t := by
    rw [he]
    exact ((hb' _).2 (hn₀ _)).2
  let Z := fun a : ℝ => (d:ℝ) * a
  let J := fun a : ℝ => k * a
  have cz : Continuous Z := continuous_const.mul continuous_id
  have cj : Continuous J := continuous_const.mul continuous_id
  have hd : circleParam (Z 1) = circleParam (Z 0) := by
    simpa only [Z,mul_one,mul_zero,zsmul_eq_mul,zero_add] using param_period.zsmul d 0
  have hk : w (J 1) = w (J 0) := by simpa only [J,mul_one,mul_zero,zero_add] using hp 0
  have hev : G (Z 1) - G (Z 0) = H (J 1) - H (J 0) := by
    have hx₁ := integer_shift hj d 0
    have hx₂ := hD 0
    simp only [zero_add] at hx₁ hx₂
    simp only [Z,J,mul_one,mul_zero,hx₁,hx₂,add_sub_cancel_left]
  obtain ⟨q,hq,hq',h1,h2,h3⟩ := hu _ _ _ _
    (hb.comp (continuous_circleParam.comp cz)) (hw.comp cj)
    (fun _ => (hb' _).1) (fun _ => (hw' _).1.1) (congrArg b hd) hk
    (hG.comp cz) (hH.comp cj) (fun _ => hG' _) (fun _ => hH' _) hev
  have hq₀ : Continuous (P ∘ q) := continuous_iff_continuousAt.mpr fun p =>
    ((hq' p).1 (hq' p).2).1.comp hq.continuousAt
  have heq : (d : ℝ) = k := by
    refine twist_count h hs t (P ∘ q) hq₀ (fun z => ((hq' z).1 (hq' z).2).2)
      (fun s => congrArg P (h3 s)) m hm' he' hb₀ hm₀ d ?_ r k ?_
    · intro a
      rw [Function.comp_apply,h1,he]
      rfl
    intro a
    rw [Function.comp_apply,h2]
    exact (hw' _).2.2
  exact ⟨H,hH,hH',fun a => by rw [hD,← heq,Complex.ofReal_intCast]⟩

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

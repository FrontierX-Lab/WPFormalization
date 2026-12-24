import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology CStarAlgebra

namespace WP.V5.Spectral

private theorem isolated_piecewise_continuousOn (S : Set ℝ) (x ε : ℝ) (hε : 0 < ε)
    (hIso : ∀ y ∈ S, y ∈ Ioo (x - ε) (x + ε) → y = x)
    (a : ℝ) (g : ℝ → ℝ) (hg : ContinuousOn g ({x}ᶜ : Set ℝ)) :
    ContinuousOn (fun y => if y = x then a else g y) S := by
  intro y hy
  by_cases hey : y = x
  · subst y
    have hNear : ∀ᶠ y in 𝓝[S] x, y = x := by
      have hN : ∀ᶠ y in 𝓝 x, y ∈ Ioo (x - ε) (x + ε) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      have hLocal : ∀ᶠ y in 𝓝[S] x, y ∈ Ioo (x - ε) (x + ε) :=
        hN.filter_mono nhdsWithin_le_nhds
      filter_upwards [hLocal, self_mem_nhdsWithin] with y hy' hS
      exact hIso y hS hy'
    have hEq : (fun y => if y = x then a else g y) =ᶠ[𝓝[S] x] (fun _ => a) :=
      hNear.mono (fun y hy' => ite_eq_left hy')
    exact continuousWithinAt_const.congr_of_eventuallyEq hEq (by simp)
  · have hy' : y ∈ ({x}ᶜ : Set ℝ) := hey
    have hOpen : IsOpen ({x}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hNear : ∀ᶠ z in 𝓝 y, z ≠ x := hOpen.mem_nhds hy'
    have hEq : (fun z => if z = x then a else g z) =ᶠ[𝓝 y] g :=
      hNear.mono (fun z hz => ite_eq_right hz)
    exact (((hg y hy').continuousAt (hOpen.mem_nhds hy')).congr_of_eventuallyEq hEq).continuousWithinAt

/-- On a bounded self-adjoint Hilbert-space operator, an isolated real value
admits a bounded reduction onto its eigenspace. The complementary factor
is given by the reciprocal away from the isolated value. -/
theorem exists_bounded_isolated_spectral_reduction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (x ε : ℝ) (hε : 0 < ε)
    (hIso : ∀ y ∈ spectrum ℝ R, y ∈ Ioo (x - ε) (x + ε) → y = x) :
    ∃ P Q : H →L[ℂ] H, ∀ v : H,
      R (P v) = (x : ℂ) • P v ∧ v - P v = Q (R v - (x : ℂ) • v) := by
  let f (y : ℝ) : ℝ := if y = x then 1 else 0
  let g (y : ℝ) : ℝ := if y = x then 0 else (y - x)⁻¹
  let P := cfc f R
  let Q := cfc g R
  have hfc : ContinuousOn f (spectrum ℝ R) :=
    isolated_piecewise_continuousOn _ x ε hε hIso 1 (fun _ => 0) continuousOn_const
  have hAway : ContinuousOn (fun y : ℝ => (y - x)⁻¹) ({x}ᶜ : Set ℝ) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀
      (fun y hy => sub_ne_zero.mpr hy)
  have hgc : ContinuousOn g (spectrum ℝ R) :=
    isolated_piecewise_continuousOn _ x ε hε hIso 0 (fun y => (y - x)⁻¹) hAway
  let T : H →L[ℂ] H := R - algebraMap ℝ (H →L[ℂ] H) x
  have hT : cfc (fun y : ℝ => y - x) R = T := by
    rw [cfc_sub (fun y : ℝ => y) (fun _ => x), cfc_id' ℝ R hR, cfc_const x R hR]
  have hTc : ContinuousOn (fun y : ℝ => y - x) (spectrum ℝ R) :=
    (continuous_id.sub continuous_const).continuousOn
  have hTP : T * P = 0 := by
    change T * cfc f R = 0
    rw [← hT, ← cfc_mul _ _ _ hTc hfc]
    apply (cfc_congr ?_).trans (cfc_const_zero ℝ R)
    intro y _
    by_cases he : y = x <;> simp [f, he]
  have hQT : Q * T = 1 - P := by
    change cfc g R * T = 1 - cfc f R
    rw [← hT, ← cfc_mul _ _ _ hgc hTc, ← cfc_const_one ℝ R, ← cfc_sub _ f _ continuousOn_const hfc]
    apply cfc_congr
    intro y _
    by_cases he : y = x
    · simp [f, g, he]
    · simp [f, g, he, sub_ne_zero.mpr he]
  refine ⟨P, Q, fun v => ?_⟩
  have ha := congrArg (fun B : H →L[ℂ] H => B v) hTP
  have hb := congrArg (fun B : H →L[ℂ] H => B v) hQT
  change R (P v) - (x : ℂ) • P v = 0 at ha
  change Q (R v - (x : ℂ) • v) = v - P v at hb
  exact ⟨sub_eq_zero.mp ha, hb.symm⟩

end WP.V5.Spectral

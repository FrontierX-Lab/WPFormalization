import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PositiveLocalPinchingGreenRows
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The exact periodized Green row is C¹ on the separated radial
transition, permitting integration by parts in the actual area variable. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

set_option maxHeartbeats 750000 in
-- The two original radial charts have distinct physical coordinate domains.
/-- C¹ physical radial readout on the entire separated original band.
At the limiting cusp, the discarded sign contributes exactly zero. -/
theorem actual_separated_pinching_radial_C1 (z : ℂ) (ell b θ : ℝ)
    (hz : 1/2 < z.re) (he : 0 ≤ ell) (hb : ell = 0 → b ≤ 1) :
    let A₀ := if ell = 0 then max (2*b) 0 else max b 0
    let V := Ioi A₀
    ContDiffOn ℝ 1 (fun a => pinchingSeparatedGreenRow z ell a b θ) V ∧
      ∀ a ∈ V, HasDerivAt (fun x => pinchingSeparatedGreenRow z ell x b θ)
        (pinchingSeparatedNormalRow z ell a b θ) a := by
  dsimp only
  let A₀ := if ell = 0 then max (2*b) 0 else max b 0
  let V := Ioi A₀
  let α := Int.fract θ
  have hα : α ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hα' : |α| ≤ 1 := by simpa only [abs_of_nonneg hα.1] using hα.2
  let G (a : ℝ) := pinchingSeparatedGreenRow z ell a b α
  let D (a : ℝ) := pinchingSeparatedNormalRow z ell a b α
  let N (v : ℂ × ℝ × ℝ × ℝ) := pinchingSeparatedNormalRow v.1 v.2.1 v.2.2.1 b v.2.2.2
  have h₁ (a : ℝ) (ha : a ∈ V) : ContinuousAt D a ∧ HasDerivAt G (D a) a := by
    let P (x : ℝ) : ℂ × ℝ × ℝ × ℝ := (z,ell,x,α)
    have hP : Continuous P := continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    rcases he.eq_or_lt with h | h
    swap
    · let B := max b 0
      let A := (B+a)/2
      let A₁ := a+1
      have hBa : B < a := by simpa only [V,A₀,ite_eq_right h.ne',mem_Ioi,B] using ha
      have hB : 0 ≤ B := le_max_right _ _
      have hBA : B < A := by dsimp only [A]; linarith
      have hAa : A < a := by dsimp only [A]; linarith
      have haA₁ : a < A₁ := lt_add_one _
      let W : Set (ℂ × ℝ × ℝ × ℝ) := {p | z.re ≤ p.1.re ∧ p.1.re ≤ z.re ∧ ‖p.1‖ ≤ ‖z‖ ∧
        ell ≤ p.2.1 ∧ p.2.1 ≤ ell ∧ A ≤ p.2.2.1 ∧ p.2.2.1 ≤ A₁ ∧ |p.2.2.2| ≤ 1}
      have hI : ∀ᶠ x in 𝓝 a, x ∈ Ioo A A₁ := Ioo_mem_nhds hAa haA₁
      have hW : ∀ᶠ x in 𝓝 a, P x ∈ W := hI.mono fun x hx =>
        ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,hx.1.le,hx.2.le,hα'⟩
      have haW : a ∈ P ⁻¹' W := Filter.Eventually.self_of_nhds hW
      have hPW : Tendsto P (𝓝 a) (𝓝[W] (P a)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hP.continuousAt.tendsto,hW⟩
      have hc : ContinuousOn N W := (continuousOn_positive_local_pinching_rows ell ell A A₁
        B z.re z.re ‖z‖ b h le_rfl (hB.trans_lt hBA) (hAa.trans haA₁).le hB hBA hz
        (norm_nonneg _) (le_max_left _ _)).2
      have hN : Tendsto N (𝓝[W] (P a)) (𝓝 (N (P a))) := hc (P a) haW
      have hd : ContinuousAt (N ∘ P) a := hN.comp hPW
      change ContinuousAt D a at hd
      refine ⟨hd,?_⟩
      exact hasDerivAt_positive_local_pinching_row z ell a b α hz h (hB.trans_lt hBa)
        ((le_max_left _ _).trans_lt hBa) hα'
    have he' : ell = 0 := h.symm
    by_cases hbb : 0 < b
    swap
    · simp only [G,D,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,he',ite_eq_right hbb,
        lt_irrefl,and_false,ite_false]
      exact ⟨continuousAt_const,hasDerivAt_const _ _⟩
    have ha₀ : max (2*b) 0 < a := by simpa only [V,A₀,he',ite_true,mem_Ioi] using ha
    have hba : 2*b < a := (le_max_left _ _).trans_lt ha₀
    let A := (2*b+a)/2
    have hBA : 2*b < A := by dsimp only [A]; linarith
    have hAa : A < a := by dsimp only [A]; linarith
    have hA : 0 < A := (by positivity : 0 < 2*b).trans hBA
    have hQ : Real.sqrt (ell^2+b^2) ≤ 1 := by
      rw [he',show (0 : ℝ)^2 = 0 by norm_num,zero_add,Real.sqrt_sq_eq_abs,abs_of_pos hbb]
      exact hb he'
    let W : Set (ℂ × ℝ × ℝ × ℝ) := {p | z.re ≤ p.1.re ∧ p.1.re ≤ z.re ∧ ‖p.1‖ ≤ ‖z‖ ∧
      0 ≤ p.2.1 ∧ p.2.1 ≤ A ∧ A ≤ p.2.2.1 ∧
      Real.sqrt (p.2.1^2+b^2) ≤ 1 ∧ p.2.2.2 ∈ Icc (0 : ℝ) 1}
    have hEA : ell ≤ A := by simpa only [he'] using hA.le
    have hI : ∀ᶠ x in 𝓝 a, x ∈ Ioi A := Ioi_mem_nhds hAa
    have hW : ∀ᶠ x in 𝓝 a, P x ∈ W := hI.mono fun x hx =>
      ⟨le_rfl,le_rfl,le_rfl,he,hEA,hx.le,hQ,hα⟩
    have haW : a ∈ P ⁻¹' W := Filter.Eventually.self_of_nhds hW
    have hPW : Tendsto P (𝓝 a) (𝓝[W] (P a)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hP.continuousAt.tendsto,hW⟩
    have hR := continuousOn_pinching_retained_rows z.re z.re A ‖z‖ b
      hz hA (norm_nonneg _) hbb (by linarith)
    have hc : ContinuousOn N W := hR.2.1
    have hN : Tendsto N (𝓝[W] (P a)) (𝓝 (N (P a))) := hc (P a) haW
    have hd : ContinuousAt (N ∘ P) a := hN.comp hPW
    change ContinuousAt D a at hd
    exact ⟨hd,hR.2.2 (P a) haW hAa⟩
  have hV : IsOpen V := isOpen_Ioi
  have hDC : ContinuousOn D V := fun x hx => (h₁ x hx).1.continuousWithinAt
  have hC : ContDiffOn ℝ 1 G V := (contDiffOn_one_iff_derivWithin hV.uniqueDiffOn).mpr
    ⟨fun x hx => (h₁ x hx).2.differentiableAt.differentiableWithinAt,
      hDC.congr (fun x hx => by rw [derivWithin_of_isOpen hV hx,(h₁ x hx).2.deriv])⟩
  have hRep : α+(Int.floor θ : ℝ)=θ := Int.fract_add_floor θ
  have hG : (fun a => pinchingSeparatedGreenRow z ell a b θ) = G := by
    funext a
    simpa only [hRep] using (pinching_separated_rows_add_integer z ell a b α (Int.floor θ)).1
  have hD : (fun a => pinchingSeparatedNormalRow z ell a b θ) = D := by
    funext a
    simpa only [hRep] using (pinching_separated_rows_add_integer z ell a b α (Int.floor θ)).2
  rw [hG]
  refine ⟨hC,fun a ha => ?_⟩
  change HasDerivAt G ((fun a => pinchingSeparatedNormalRow z ell a b θ) a) a
  rw [hD]
  exact (h₁ a ha).2

end WP.V5.Spectral.SchulzeExact

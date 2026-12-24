module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Local minimum calculus for the exact Euclidean Laplacian used by the
hyperbolic eigenfunction equation. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace WP.Analysis

private theorem second_deriv_nonneg_of_localMin {f : ℝ → ℝ} {x : ℝ}
    (h : IsLocalMin f x) (hCont : ContinuousAt f x) : 0 ≤ deriv (deriv f) x := by
  by_contra! hLt
  have hMax := isLocalMax_of_deriv_deriv_neg hLt h.deriv_eq_zero hCont
  have hEq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h,hMax] with y hy hz
    exact le_antisymm hz hy
  have hZero := hEq.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at hZero
  linarith only [hLt,hZero]

private theorem hasDerivAt_affineLine (z v : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => z + u • v) v t := by
  simpa only [id_eq, one_smul] using! ((hasDerivAt_id t).smul_const v).const_add z

theorem second_deriv_affineLine (O : Set ℂ) (hO : IsOpen O) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f O) {z : ℂ} (hz : z ∈ O) (v : ℂ) :
    deriv (deriv (fun t : ℝ => f (z + t • v))) 0 = iteratedFDeriv ℝ 2 f z ![v,v] := by
  let A : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let L (t : ℝ) : ℂ := z + t • v
  have hL0 : L 0 = z := by simp [L]
  have hLC : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, L t ∈ O :=
    hLC.continuousAt.preimage_mem_nhds (hO.mem_nhds (hL0 ▸ hz))
  have hDeriv : deriv (f ∘ L) =ᶠ[𝓝 0] (A ∘ fderiv ℝ f) ∘ L := by
    filter_upwards [hNear] with t ht
    have hd := (hf.contDiffAt (hO.mem_nhds ht)).differentiableAt (by decide)
    have hline : HasDerivAt L v t := hasDerivAt_affineLine z v t
    exact (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv
  change deriv (deriv (f ∘ L)) 0 = _
  rw [hDeriv.deriv_eq]
  have hfC : ContDiffAt ℝ 2 f z := hf.contDiffAt (hO.mem_nhds hz)
  have hF := (hfC.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hA := A.hasFDerivAt.comp z hF.hasFDerivAt
  have hAL : HasFDerivAt (A ∘ fderiv ℝ f) (A.comp (fderiv ℝ (fderiv ℝ f) z)) (L 0) :=
    hL0 ▸ hA
  have hline : HasDerivAt L v 0 := hasDerivAt_affineLine z v 0
  rw [(hAL.comp_hasDerivAt 0 hline).deriv,
    ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply]
  rfl

theorem laplacian_nonneg_of_localMin (O : Set ℂ) (hO : IsOpen O) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f O) {z : ℂ} (hz : z ∈ O) (hMin : IsLocalMin f z) :
    0 ≤ Δ f z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have h (v : ℂ) : 0 ≤ iteratedFDeriv ℝ 2 f z ![v,v] := by
    rw [← second_deriv_affineLine O hO hf hz]
    let L (t : ℝ) : ℂ := z + t • v
    have hL0 : L 0 = z := by simp [L]
    have hLC : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    have hF : ContinuousAt f (L 0) := by
      rw [hL0]
      exact (hf.contDiffAt (hO.mem_nhds hz)).continuousAt
    have hM : IsLocalMin f (L 0) := hL0 ▸ hMin
    exact second_deriv_nonneg_of_localMin (hM.comp_continuous hLC.continuousAt)
      (hF.comp hLC.continuousAt)
  exact add_nonneg (h 1) (h Complex.I)

end WP.Analysis

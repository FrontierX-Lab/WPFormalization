import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Resolvent comparison on the specified domains, before applying the
identities to the original surface and model cylinder. -/

noncomputable section
set_option autoImplicit false

open Set InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

section Hilbert

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Below zero, the original nonnegative operator gives a uniform bound on
the resolvent independently of the underlying surface. -/
theorem negative_resolvent_apply_bound (A : H →ₗ.[ℂ] H)
    (hA : ∀ v : A.domain, 0 ≤ (inner ℂ (v : H) (A v)).re) (β : ℝ) (hβ : β < 0)
    (R : H →L[ℂ] H) (hRight : ∀ f : H, ∃ h : R f ∈ A.domain,
      A ⟨R f,h⟩ - (β : ℂ) • R f = f) (f : H) :
    ‖R f‖ ≤ ‖f‖ / (-β) := by
  by_cases hZero : R f = 0
  · rw [hZero,norm_zero]
    exact div_nonneg (norm_nonneg _) (neg_nonneg.mpr hβ.le)
  have hNorm : 0 < ‖R f‖ := norm_pos_iff.mpr hZero
  obtain ⟨hDom,hEq⟩ := hRight f
  let v : A.domain := ⟨R f,hDom⟩
  have hNonneg : 0 ≤ (inner ℂ (R f) (A v)).re := hA v
  have hEnergy : (-β) * ‖R f‖ ^ 2 ≤ (inner ℂ (R f) f).re := by
    change A v - (β : ℂ) • R f = f at hEq
    have hSelf : (inner ℂ (R f) (R f)).re = ‖R f‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (R f)
    have hInner := congrArg (fun y : H => (inner ℂ (R f) y).re) hEq
    rw [← hInner,inner_sub_right,Complex.sub_re,inner_smul_right,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hSelf]
    linarith only [hNonneg]
  have hBound : (-β) * ‖R f‖ ^ 2 ≤ ‖R f‖ * ‖f‖ :=
    hEnergy.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  apply (le_div_iff₀ (neg_pos.mpr hβ)).mpr
  apply (le_of_mul_le_mul_left _ hNorm)
  nlinarith only [hBound]

/-- Testing an approximate compact solution on the original graph controls
the error of the actual resolvent by the size of its residual. -/
theorem negative_resolvent_residual_bound (A : H →ₗ.[ℂ] H)
    (hA : ∀ v : A.domain, 0 ≤ (inner ℂ (v : H) (A v)).re) (β : ℝ) (hβ : β < 0)
    (R : H →L[ℂ] H) (hRight : ∀ f : H, ∃ h : R f ∈ A.domain,
      A ⟨R f,h⟩ - (β : ℂ) • R f = f)
    (hLeft : ∀ u : A.domain, R (A u - (β : ℂ) • (u : H)) = (u : H))
    (u : A.domain) (f : H) :
    ‖R f - (u : H)‖ ≤ ‖f - (A u - (β : ℂ) • (u : H))‖ / (-β) := by
  have h := negative_resolvent_apply_bound A hA β hβ R hRight
    (f - (A u - (β : ℂ) • (u : H)))
  rwa [map_sub,hLeft u] at h

/-- An exact cutoff identity on the compact graph passes to the closed
operator graph once the two transported components are graph-norm bounded. -/
theorem cutoff_closed_graph_of_compact_graph
    (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K) (core : Set (H × H))
    (hCore : (A.graph : Set (H × H)) = closure core) (hB : B.IsClosed)
    (T : H →L[ℂ] K) (C : (H × H) →L[ℂ] K)
    (hTransfer : ∀ p ∈ core, (T p.1,T p.2 + C p) ∈ B.graph) :
    ∀ p ∈ A.graph, (T p.1,T p.2 + C p) ∈ B.graph := by
  let f (p : H × H) := (T p.1, T p.2 + C p)
  have hf : Continuous f :=
    (T.continuous.comp continuous_fst).prodMk
      ((T.continuous.comp continuous_snd).add C.continuous)
  have hClosed : IsClosed (f ⁻¹' (B.graph : Set (K × K))) := hB.preimage hf
  intro p hp
  have hp' : p ∈ closure core := hCore ▸ hp
  exact closure_minimal hTransfer hClosed hp'

/-- Compare a surface resolvent with a model resolvent through the same
cutoff. The remainder is the commutator on the actual operator domains. -/
theorem cutoff_resolvent_commutator (A : H →ₗ.[ℂ] H) (B : K →ₗ.[ℂ] K)
    (z : ℂ) (R : H →L[ℂ] H) (S : K →L[ℂ] K)
    (T : H →L[ℂ] K) (C : A.domain → K)
    (hDom : ∀ u : A.domain, T (u : H) ∈ B.domain)
    (hDiff : ∀ u : A.domain, B ⟨T (u : H),hDom u⟩ - T (A u) = C u)
    (hRight : ∀ f : H, ∃ h : R f ∈ A.domain, A ⟨R f,h⟩ - z • R f = f)
    (hLeft : ∀ v : B.domain, S (B v - z • (v : K)) = (v : K)) (f : H) :
    T (R f) - S (T f) = S (C ⟨R f,(hRight f).choose⟩) := by
  let u : A.domain := ⟨R f,(hRight f).choose⟩
  let v : B.domain := ⟨T (u : H),hDom u⟩
  have hf : A u - z • (u : H) = f := (hRight f).choose_spec
  change (v : K) - S (T f) = S (C u)
  rw [← hLeft v,← map_sub]
  congr 1
  rw [← hf,map_sub,map_smul]
  change B v - z • (v : K) - (T (A u) - z • (v : K)) = C u
  rw [← hDiff u]
  change B v - z • (v : K) - (T (A u) - z • (v : K)) = B v - T (A u)
  abel

end Hilbert

end WP.V5.Spectral.SchulzeExact

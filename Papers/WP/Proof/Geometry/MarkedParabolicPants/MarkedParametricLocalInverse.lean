import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

/-! Smooth local inversion of a true parameter-preserving family which is
the identity at its reference parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Topology

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

private def parametricShear (A : ℝ →L[ℝ] ℂ) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) where
  toFun p := (p.1,A p.1+p.2)
  invFun p := (p.1,p.2-A p.1)
  left_inv p := by ext <;> simp [add_comm]
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp <;> abel
  map_smul' a p := by
    ext <;> simp [smul_add]
    exact A.map_smul a p.1
  continuous_toFun := continuous_fst.prodMk ((A.continuous.comp continuous_fst).add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (A.continuous.comp continuous_fst))

/-- The total derivative is invertible at every original fixed fibre point. -/
theorem total_family_derivative_at_identity {F : ℝ × ℂ → ℂ} (s₀ : ℝ) (z₀ : ℂ)
    (hF : DifferentiableAt ℝ F (s₀,z₀))
    (hBase : (fun z : ℂ => F (s₀,z)) =ᶠ[𝓝 z₀] id) :
    ∃ D : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ),
      HasFDerivAt (fun p => (p.1,F p)) (D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (s₀,z₀) := by
  let L := fderiv ℝ F (s₀,z₀)
  have hDeriv : HasFDerivAt F L (s₀,z₀) := hF.hasFDerivAt
  have hIn : HasFDerivAt (fun z : ℂ => (s₀,z)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z₀ := by
    simpa [ContinuousLinearMap.inr] using
      (hasFDerivAt_const (c := s₀) (x := z₀)).prodMk (hasFDerivAt_id z₀)
  have hSl : HasFDerivAt (fun z : ℂ => F (s₀,z)) (L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z₀ :=
    hDeriv.comp z₀ hIn
  have hSlId : HasFDerivAt (fun z : ℂ => F (s₀,z)) (ContinuousLinearMap.id ℝ ℂ) z₀ :=
    (hasFDerivAt_id z₀).congr_of_eventuallyEq hBase
  have hL := hSl.unique hSlId
  have hLz (z : ℂ) : L (0,z) = z :=
    DFunLike.congr_fun hL z
  let A := L.comp (ContinuousLinearMap.inl ℝ ℝ ℂ)
  let D := parametricShear A
  refine ⟨D,?_⟩
  convert (hasFDerivAt_fst (𝕜 := ℝ) (p := (s₀,z₀))).prodMk hDeriv using 1
  apply ContinuousLinearMap.ext
  intro p
  change (p.1,A p.1 + p.2) = (p.1,L p)
  have he : (p.1,(0 : ℂ)) + ((0 : ℝ),p.2) = p := by ext <;> simp
  rw [← he, map_add, hLz]
  simp [A]

/-- The genuine total map has an open inverse chart at the reference fibre,
with a smooth inverse at the original image point. -/
theorem total_family_local_inverse_at_identity {F : ℝ × ℂ → ℂ} (s₀ : ℝ) (z₀ : ℂ)
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F (s₀,z₀))
    (hBase : (fun z : ℂ => F (s₀,z)) =ᶠ[𝓝 z₀] id) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ),
      (e : ℝ × ℂ → ℝ × ℂ) = (fun p => (p.1,F p)) ∧ (s₀,z₀) ∈ e.source ∧
      ContDiffAt ℝ (⊤ : ℕ∞) e.symm (s₀,F (s₀,z₀)) := by
  obtain ⟨D,hD⟩ := total_family_derivative_at_identity s₀ z₀ (hF.differentiableAt (by norm_num)) hBase
  let G : ℝ × ℂ → ℝ × ℂ := fun p => (p.1,F p)
  have hG : ContDiffAt ℝ (⊤ : ℕ∞) G (s₀,z₀) := contDiff_fst.contDiffAt.prodMk hF
  have hN : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by norm_num
  let e := hG.toOpenPartialHomeomorph G hD hN
  refine ⟨e,rfl,hG.mem_toOpenPartialHomeomorph_source hD hN,?_⟩
  exact hG.to_localInverse hD hN

#print axioms total_family_derivative_at_identity
#print axioms total_family_local_inverse_at_identity

end WP.V5.Stage1.MarkedPantsFamilyProposal

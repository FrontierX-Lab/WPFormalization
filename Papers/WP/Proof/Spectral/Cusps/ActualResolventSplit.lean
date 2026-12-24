import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback
import Papers.WP.Proof.Spectral.Classical.UnboundedResolventReduction

/-! Reduction of the actual cusp splitting to preservation of the
all-height cusp kernel by one genuine resolvent. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Task2.CriticalMoving.Cusps

open WP.Geometry.HyperbolicModel PartialSpectral

variable {Γ : Subgroup SL(2,ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : CuspAtlas Γ) (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
local notation "A" => ActualOperator.laplacian Γ hG
local notation "H" => ActualPDE.L2Space Γ
local notation "V" => cuspidalSubspace C

/-- A single real resolvent preserving the true cuspidal kernel makes the
cuspidal orthogonal projection preserve the actual closed operator domain
and commute with the original partial Laplacian on that domain. -/
theorem actual_cuspidal_projection_reduces_of_resolvent
    (b : ℝ) (R : H →L[ℂ] H)
    (hRight : ∀ y : H, ∃ hy : R y ∈ (A).domain, A ⟨R y,hy⟩ - (b : ℂ) • R y = y)
    (hLeft : ∀ v : (A).domain, R (A v - (b : ℂ) • (v : H)) = (v : H))
    (hCusp : ∀ u ∈ V, R u ∈ V) :
    letI : CompleteSpace V :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    ∀ x : (A).domain, ∃ hx : (V).starProjection (x : H) ∈ (A).domain,
      A ⟨(V).starProjection (x : H),hx⟩ = (V).starProjection (A x) := by
  let : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hFormal := ActualOperator.laplacian_formal_adjoint_of_compact_core Γ hG
  have hy := bounded_real_resolvent_selfAdjoint A hFormal b R hRight
  have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hy
  have hOrth (w : H) (hw : w ∈ (V)ᗮ) : R w ∈ (V)ᗮ := by
    intro u hu
    exact (hSym u w).symm.trans (hw (R u) (hCusp u hu))
  have hComm (w : H) : (V).starProjection (R w) = R ((V).starProjection w) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
      (hCusp _ ((V).starProjection_apply_mem w))
    rw [←map_sub]
    exact hOrth _ ((V).sub_starProjection_mem_orthogonal w)
  change ∀ x : (A).domain, ∃ hx : (V).starProjection (x : H) ∈ (A).domain,
    A ⟨(V).starProjection (x : H),hx⟩ = (V).starProjection (A x)
  intro v
  let y := A v - (b : ℂ) • (v : H)
  have hRy : R y = (v : H) := hLeft v
  have hEq : R ((V).starProjection y) = (V).starProjection (v : H) := by
    rw [←hComm,hRy]
  obtain ⟨hp,hOp⟩ := hRight ((V).starProjection y)
  have hp' : (V).starProjection (v : H) ∈ (A).domain := hEq ▸ hp
  refine ⟨hp',?_⟩
  have hArg : (⟨R ((V).starProjection y),hp⟩ : (A).domain) =
      ⟨(V).starProjection (v : H),hp'⟩ := Subtype.ext hEq
  rw [hArg,hEq] at hOp
  change A ⟨(V).starProjection (v : H),hp'⟩ - (b : ℂ) • (V).starProjection (v : H) =
    (V).starProjection (A v - (b : ℂ) • (v : H)) at hOp
  rw [map_sub,map_smul] at hOp
  simpa only [sub_add_cancel] using congrArg (fun z : H => z + (b : ℂ) • (V).starProjection (v : H)) hOp

/-- The already proved cutoff Fubini and multiplicity statements attach to
the real-resolvent reduction on the same native surface. -/
theorem actual_spectralSplit_of_cuspidal_resolvent
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (b : ℝ) (R : H →L[ℂ] H)
    (hRight : ∀ y : H, ∃ hy : R y ∈ (A).domain, A ⟨R y,hy⟩ - (b : ℂ) • R y = y)
    (hLeft : ∀ v : (A).domain, R (A v - (b : ℂ) • (v : H)) = (v : H))
    (hCusp : ∀ u ∈ V, R u ∈ V) :
    SpectralSplitIdentificationTarget C hG := by
  let : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  apply actual_spectralSplit_of_eigenspaces C hG
  intro lam hlam
  let E := eigenspace A lam
  have hR : residualEigenspace C hG lam = E ⊓ (V)ᗮ := by
    have hLow : 0 ≤ lam ∧ lam < 1 / 4 := ⟨hlam.1,hlam.2⟩
    simp only [residualEigenspace, if_pos hLow, E]
  change E = (E ⊓ V) ⊔ residualEigenspace C hG lam
  rw [hR]
  apply le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro v hv
  have hD : v ∈ (A).domain := (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff A lam v).mp hv |>.1
  have hEigen := (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff A lam v).mp hv |>.2
  obtain ⟨hp,hQ⟩ := actual_cuspidal_projection_reduces_of_resolvent C hG b R hRight hLeft hCusp ⟨v,hD⟩
  let p := (V).starProjection v
  have hP : p ∈ E := by
    apply (WP.V5.Spectral.FunnelSmallSpectrumProof.mem_eigenspace_iff A lam p).mpr
    refine ⟨hp,?_⟩
    rw [hQ,hEigen,map_smul]
  have hp' : p ∈ E ⊓ V := ⟨hP,(V).starProjection_apply_mem v⟩
  have hq' : v-p ∈ E ⊓ (V)ᗮ := ⟨E.sub_mem hv hP,(V).sub_starProjection_mem_orthogonal v⟩
  exact Submodule.mem_sup.mpr ⟨p,hp',v-p,hq',by abel⟩

/-- On the actual noncompact finite-area surface, the remaining
condition can be stated directly for solutions of one positively shifted
native equation. The negative resolvent and all multiplicities are
supplied by the existing actual operator results. -/
theorem actual_spectralSplit_of_shifted_equation_cuspKernel
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hNC : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (b : ℝ) (hb : 0 < b)
    (hKernel : ∀ u : (A).domain, A u + (b : ℂ) • (u : H) ∈ V → (u : H) ∈ V) :
    SpectralSplitIdentificationTarget C hG := by
  have hRes : IsResolventAt A ((-b : ℝ) : ℂ) := by
    by_contra h
    exact (not_le_of_gt (neg_lt_zero.mpr hb))
      ((ActualOperator.finite_area_noncompact_spectrum Γ hG hNC).1
        (show -b ∈ realSpectrum A from h))
  obtain ⟨R,hRight,hLeft⟩ := hRes
  apply actual_spectralSplit_of_cuspidal_resolvent C hG (-b) R hRight hLeft
  intro u hu
  obtain ⟨hD,hEval⟩ := hRight u
  have hEquation : A ⟨R u,hD⟩ + (b : ℂ) • R u = u := by simpa using hEval
  exact hKernel ⟨R u,hD⟩ (hEquation.symm ▸ hu)

end WP.V5.Task2.CriticalMoving.Cusps

import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainWeakGraphClosed
import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainWeakGraphDense
import Papers.WP.Proof.Spectral.OperatorFormCore.FriedrichsExtendedDual

/-! The actual Neumann realization of the literal domain weak form, through
its complete weak-gradient graph and the original Riesz representation. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm WP.V5.Spectral.OperatorFormCore

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

/-- Hilbert product of actual mass and normalized weak-gradient spaces. -/
abbrev DomainFormAmbient := WithLp 2 (DomainL2 Γ C × DomainGradientLp Γ C)

/-- The original domain graph with its quadratic Hilbert product norm. -/
def domainWeakHilbertGraph : Submodule ℂ (DomainFormAmbient Γ C) :=
  (domainWeakGraph Γ C hI).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap

/-- The actual first-coordinate mass map on the weak form Hilbert space. -/
def domainWeakMassInclusion : domainWeakHilbertGraph Γ C hI →L[ℂ] DomainL2 Γ C :=
  (WithLp.fstL 2 ℂ (DomainL2 Γ C) (DomainGradientLp Γ C)).comp
    (domainWeakHilbertGraph Γ C hI).subtypeL

private theorem domainWeakHilbertGraph_isClosed (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) : IsClosed (domainWeakHilbertGraph Γ C hI : Set (DomainFormAmbient Γ C)) :=
  (isClosed_domainWeakGraph Γ C hI hInv hc hgeo).preimage (WithLp.prod_continuous_ofLp 2 _ _)

private theorem domainWeakMassInclusion_contractive : ‖domainWeakMassInclusion Γ C hI‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x.val.fst‖ ≤ 1 * ‖x.val‖
  rw [one_mul]
  exact WithLp.norm_fst_le (p := 2) (α := DomainL2 Γ C) (β := DomainGradientLp Γ C) x.val

private theorem domainWeakMassInclusion_injective (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) : Function.Injective (domainWeakMassInclusion Γ C hI) := by
  intro x y hxy
  have hx : x.val.ofLp ∈ domainWeakGraph Γ C hI := x.property
  have hy : y.val.ofLp ∈ domainWeakGraph Γ C hI := y.property
  have h₁ : x.val.ofLp.1 = y.val.ofLp.1 := hxy
  have h₂ := domainWeakGraph_second_eq Γ C hI hInv hc hgeo hx hy h₁
  exact Subtype.ext ((WithLp.ofLp_injective 2) (Prod.ext h₁ h₂))

private theorem domainWeakMassInclusion_range : range (domainWeakMassInclusion Γ C hI) =
    {x | ∃ y, (x,y) ∈ domainWeakGraph Γ C hI} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val.ofLp.2,y.property⟩
  · rintro ⟨y,hy⟩
    exact ⟨⟨WithLp.toLp 2 (x,y),hy⟩,rfl⟩

private theorem domainWeakMassInclusion_dense (hInv : Invariant Γ C) (hc : IsClosed C) :
    DenseRange (domainWeakMassInclusion Γ C hI) := by
  change Dense (range (domainWeakMassInclusion Γ C hI))
  rw [domainWeakMassInclusion_range Γ C hI]
  exact dense_domainWeakGraph_mass Γ C hI hInv hc

private theorem neumannFormEnergy_on_original_graph (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (x : domainWeakHilbertGraph Γ C hI) :
    neumannFormEnergy Γ C hI (domainWeakMassInclusion Γ C hI x) =
      ENNReal.ofReal (‖x‖ ^ 2 - ‖domainWeakMassInclusion Γ C hI x‖ ^ 2) := by
  have hX : x.val.ofLp ∈ domainWeakGraph Γ C hI := x.property
  obtain ⟨u,hu,gx,gy,hW,hL,hD,hG⟩ := (mem_domainWeakGraph_iff Γ C hI _).mp hX
  change neumannFormEnergy Γ C hI x.val.ofLp.1 =
    ENNReal.ofReal (‖x.val‖ ^ 2 - ‖x.val.ofLp.1‖ ^ 2)
  rw [← hD, neumannFormEnergy_eq_domainWeakEnergy Γ C hI hInv hc u hu,
    domainWeakEnergy_eq_gradientEnergy Γ C hI hc hgeo hW, domainGradientEnergy_eq_lintegral Γ C,
    lintegral_norm_sq_eq hL, hG, hD, WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  change ‖x.val.ofLp.2‖ ^ 2 = ‖x.val.ofLp.1‖ ^ 2 + ‖x.val.ofLp.2‖ ^ 2 - ‖x.val.ofLp.1‖ ^ 2
  ring

set_option maxHeartbeats 1400000 in
/-- The original extended weak form is exactly the energy induced by its actual mass inclusion. -/
theorem neumannFormEnergy_eq_inclusionEnergy (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (u : DomainL2 Γ C) :
    neumannFormEnergy Γ C hI u = extendedInclusionEnergy (domainWeakMassInclusion Γ C hI) u := by
  let j := domainWeakMassInclusion Γ C hI
  change neumannFormEnergy Γ C hI u = extendedInclusionEnergy j u
  unfold extendedInclusionEnergy
  apply le_antisymm
  · refine le_iInf fun x => le_iInf fun hx => ?_
    exact le_of_eq (hx ▸ neumannFormEnergy_on_original_graph Γ C hI hInv hc hgeo x)
  · by_cases hTop : neumannFormEnergy Γ C hI u = ∞
    · rw [hTop]; exact le_top
    let f : Space Γ C → ℂ := u
    let hf : MemLp f 2 (canonicalArea Γ C) := Lp.memLp u
    have hFU : hf.toLp f = u := Lp.ext hf.coeFn_toLp
    have hEq : neumannFormEnergy Γ C hI u = domainWeakEnergy Γ C hI f :=
      hFU ▸ neumannFormEnergy_eq_domainWeakEnergy Γ C hI hInv hc f hf
    have hFin : domainWeakEnergy Γ C hI f < ∞ := hEq ▸ lt_top_iff_ne_top.mpr hTop
    unfold domainWeakEnergy at hFin
    obtain ⟨gx,hx⟩ := iInf_lt_iff.mp hFin
    obtain ⟨gy,hy⟩ := iInf_lt_iff.mp hx
    obtain ⟨hW,hE⟩ := iInf_lt_iff.mp hy
    have hL := domain_normalized_gradient_memLp Γ C hc hgeo hI hW hE
    let G := hL.toLp (normalizedWeakGradient gx gy)
    have hM : (u,G) ∈ domainWeakGraph Γ C hI :=
      (mem_domainWeakGraph_iff Γ C hI _).mpr ⟨f,hf,gx,gy,hW,hL,hFU,rfl⟩
    let x : domainWeakHilbertGraph Γ C hI := ⟨WithLp.toLp 2 (u,G),hM⟩
    have hMass : j x = u := rfl
    refine iInf_le_of_le x (iInf_le_of_le hMass ?_)
    rw [← neumannFormEnergy_on_original_graph Γ C hI hInv hc hgeo x]
    rfl

/-- Actual Neumann realization with the exact original domain weak energy and
operator energy. Free boundary values are built into the original form. -/
theorem actualNeumannRealization : NeumannRealizationTarget Γ C hI := by
  intro hInv hc _ hgeo _
  let j := domainWeakMassInclusion Γ C hI
  let hComplete : CompleteSpace (domainWeakHilbertGraph Γ C hI) :=
    (domainWeakHilbertGraph_isClosed Γ C hI hInv hc hgeo).isComplete.completeSpace_coe
  let hj := domainWeakMassInclusion_injective Γ C hI hInv hc hgeo
  let hDense := domainWeakMassInclusion_dense Γ C hI hInv hc
  have hContr : ‖j‖ ≤ 1 := domainWeakMassInclusion_contractive Γ C hI
  refine ⟨inclusionOperator j hj hDense, inclusionOperator_selfAdjoint j hj hDense,
    inclusionOperator_nonnegative j hj hDense hContr, fun u => ?_⟩
  change dualEnergy (inclusionOperator j hj hDense) u = _
  exact (dualEnergy_eq_extendedInclusionEnergy j hj hDense hContr u).trans
    (neumannFormEnergy_eq_inclusionEnergy Γ C hI hInv hc hgeo u).symm

end WP.V5.Spectral.OriginalNeumannForm

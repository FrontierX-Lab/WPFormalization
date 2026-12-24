import Papers.WP.Proof.Spectral.OperatorFormCore.UnboundedIsolatedReduction
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent

/-! The original unbounded graph resolvent has a simple pole with its
orthogonal eigenspace projection at an isolated real spectral value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.OperatorFormCore
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem actual_closed_eigenspace_isClosed (A : H →ₗ.[ℂ] H)
    (hC : A.IsClosed) (v : ℝ) : IsClosed (eigenspace A v : Set H) := by
  have hEq : (eigenspace A v : Set H) = (fun x : H => (x,(v:ℂ) • x)) ⁻¹' A.graph := by
    ext x
    rw [mem_preimage,SetLike.mem_coe,mem_eigenspace_iff,SetLike.mem_coe,A.mem_graph_iff]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,rfl,h⟩
    · rintro ⟨⟨x,hx⟩,rfl,h⟩
      exact ⟨hx,h⟩
  rw [hEq]
  exact hC.preimage (continuous_id.prodMk (continuous_const.smul continuous_id))

private theorem shifted_original_graph_projection_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : ℝ)
    [hP : (eigenspace A v).HasOrthogonalProjection] (u : A.domain) :
    (eigenspace A v).starProjection (A u-(v:ℂ) • (u:H))=0 := by
  let K := eigenspace A v
  have hOrth : A u-(v:ℂ) • (u:H) ∈ Kᗮ := by
    intro x hx
    obtain ⟨hxd,hxe⟩ := (mem_eigenspace_iff A v x).mp hx
    have hFormal : A.IsFormalAdjoint A := by
      have h := A.adjoint_isFormalAdjoint hA.dense_domain
      rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
      exact h
    have h := hFormal ⟨x,hxd⟩ u
    change ⟪A ⟨x,hxd⟩,(u:H)⟫_ℂ=⟪x,A u⟫_ℂ at h
    rw [hxe,inner_smul_left,Complex.conj_ofReal] at h
    rw [inner_sub_right,inner_smul_right,←h,sub_self]
  exact congrArg Subtype.val ((K.orthogonalProjectionOnto_eq_zero_iff).mpr hOrth)

/-- Laurent decomposition of the genuine graph resolvent. The residue
operator is the orthogonal projection onto the original eigenspace. -/
theorem exists_actual_graph_resolvent_laurent
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hC : A.IsClosed)
    (hPos : ∀ u : A.domain, 0≤(inner ℂ (u:H) (A u)).re)
    (v : ℝ) (hv : 0≤v) (hvE : v∉essentialRealSpectrum A) :
    ∃ (P : H →L[ℂ] H) (Q : ℂ → H →L[ℂ] H),
      IsSelfAdjoint P ∧ (∀ x, P x∈eigenspace A v) ∧ (∀ x∈eigenspace A v, P x=x) ∧
      AnalyticAt ℂ Q (v:ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (v:ℂ), IsResolventAt A z →
        partialResolvent A z = ((v:ℂ)-z)⁻¹ • P+Q z := by
  let K := eigenspace A v
  have hK : IsClosed (K : Set H) := actual_closed_eigenspace_isClosed A hC v
  letI : CompleteSpace K := hK.completeSpace_coe
  let P : H →L[ℂ] H := K.starProjection
  have hp (x : H) : P x∈K := K.starProjection_apply_mem x
  have hFix (x : H) (hx : x∈K) : P x=x := K.starProjection_eq_self_iff.mpr hx
  have hSelf : IsSelfAdjoint P := isSelfAdjoint_starProjection K
  let S : H →L[ℂ] H := 1-P
  have hS (x : H) : S x=x-P x := by simp [S]
  have hSP (x : H) : S (P x)=0 := by rw [hS,hFix _ (hp x),sub_self]
  have hSA (u : A.domain) : P (A u-(v:ℂ) • (u:H))=0 :=
    shifted_original_graph_projection_zero A hA v u
  have hOld : ∃ C : H →L[ℂ] H, ∀ u : A.domain,
      S (u:H)=C (A u-(v:ℂ) • (u:H)) ∧ C (P (u:H))=0 := by
    by_cases hV : v∈realSpectrum A
    · obtain ⟨P₀,C₀,hP₀,hC₀⟩ := exists_isolated_unbounded_spectral_reduction A hA hC hPos hv
        ((mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue A hvE).mp hV).2.2
      let C := S.comp (C₀.comp S)
      refine ⟨C,fun u => ⟨?_,?_⟩⟩
      · change S (u:H)=S (C₀ (S (A u-(v:ℂ) • (u:H))))
        rw [hS (A u-(v:ℂ) • (u:H)),hSA,sub_zero,←hC₀ u,map_sub,hS (P₀ (u:H)),hFix _ (hP₀ _),sub_self,sub_zero]
      · change S (C₀ (S (P (u:H))))=0
        rw [hSP,map_zero,map_zero]
    · have hvR : IsResolventAt A (v:ℂ) := by
        by_contra h
        exact hV h
      have hEK : K=⊥ := by
        by_contra hNe
        exact hV (isEigenvalue_mem_realSpectrum A hNe)
      have hP0 (x : H) : P x=0 := by
        have h := hp x
        rw [hEK,Submodule.mem_bot] at h
        exact h
      refine ⟨partialResolvent A (v:ℂ),fun u => ⟨?_,?_⟩⟩
      · rw [hS,hP0,sub_zero,partialResolvent_left A (v:ℂ) hvR]
      · rw [hP0,map_zero]
  obtain ⟨C,hC_eq⟩ := hOld
  let B (z : ℂ) : H →L[ℂ] H := 1-(z-(v:ℂ)) • C
  let Q (z : ℂ) : H →L[ℂ] H := Ring.inverse (B z)*C
  have hBA : AnalyticAt ℂ B (v:ℂ) := analyticAt_const.sub
    ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  have hBv : B (v:ℂ)=1 := by simp [B]
  have hBI : IsUnit (B (v:ℂ)) := hBv ▸ isUnit_one
  have hInv : AnalyticAt ℂ (fun z => Ring.inverse (B z)) (v:ℂ) :=
    (analyticOnNhd_inverse (𝕜 := ℂ) (A := H →L[ℂ] H) (B (v:ℂ)) hBI).comp hBA
  refine ⟨P,Q,hSelf,hp,hFix,hInv.mul analyticAt_const,?_⟩
  have hUnitNear : ∀ᶠ z : ℂ in 𝓝 (v:ℂ), IsUnit (B z) :=
    hBA.continuousAt.eventually (Units.isOpen.mem_nhds hBI)
  filter_upwards [hUnitNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hUnit hz hRes
  have hz' : (v:ℂ)-z≠0 := sub_ne_zero.mpr (Ne.symm hz)
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨hDom,hEval⟩ := partialResolvent_right A z hRes f
  let u : A.domain := ⟨partialResolvent A z f,hDom⟩
  have hR : A u-z • (u:H)=f := hEval
  have hShift : A u-(v:ℂ) • (u:H)=f+(z-(v:ℂ)) • (u:H) := by
    rw [←hR,sub_smul]
    abel
  have hPu : P (u:H) = ((v:ℂ)-z)⁻¹ • P f := by
    have h := hSA u
    rw [hShift,map_add,map_smul,←neg_sub,neg_smul] at h
    have hP' : ((v:ℂ)-z) • P (u:H)=P f := (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)).symm
    rw [←hP',smul_smul,inv_mul_cancel₀ hz',one_smul]
  have hSu : S (u:H)=Q z f := by
    have hEq := (hC_eq u).1
    have hCu : C (u:H)=C (S (u:H)) := calc
      _ = C (S (u:H)+P (u:H)) := congrArg C (by rw [hS,sub_add_cancel])
      _ = _ := by rw [map_add,(hC_eq u).2,add_zero]
    rw [hShift,map_add,map_smul,hCu] at hEq
    have hB : B z (S (u:H))=C f := by
      change S (u:H)-(z-(v:ℂ)) • C (S (u:H))=C f
      have h := congrArg (fun w : H => w-(z-(v:ℂ)) • C (S (u:H))) hEq
      simpa only [add_sub_cancel_right] using h
    have hQ : Ring.inverse (B z) (B z (S (u:H)))=S (u:H) := by
      change (Ring.inverse (B z)*B z) (S (u:H))=S (u:H)
      rw [Ring.inverse_mul_cancel _ hUnit]
      rfl
    rw [hB] at hQ
    exact hQ.symm
  change (u:H)=((v:ℂ)-z)⁻¹ • P f+Q z f
  rw [←hPu,←hSu,hS]
  abel

#print axioms exists_actual_graph_resolvent_laurent

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue

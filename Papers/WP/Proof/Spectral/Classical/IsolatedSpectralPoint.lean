import Papers.WP.Proof.Spectral.Classical.UnboundedResolventReduction
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

/-! An isolating neighborhood yields a nonzero continuous-functional-calculus
projection for the bounded real resolvent, then a genuine domain eigenvector. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u

namespace WP.V5.Spectral.IsolatedSpectralPointClassical

open Set Filter WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped Topology

private theorem bounded_isolated_eigenvector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (x ε : ℝ) (hε : 0<ε)
    (hx : x∈spectrum ℝ R)
    (hIso : ∀ y∈spectrum ℝ R, y∈Ioo (x-ε) (x+ε) → y=x) :
    ∃ v : H, v≠0 ∧ R v=(x:ℂ) • v := by
  let f (y : ℝ) := max 0 (1-|y-x|/ε)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hxF : f x=1 := by simp [f]
  have hProd : ∀ y∈spectrum ℝ R, (y-x)*f y=0 := by
    intro y hy
    by_cases hNear : |y-x|<ε
    · have h := abs_lt.mp hNear
      rw [hIso y hy ⟨by linarith only [h.1],by linarith only [h.2]⟩,sub_self,zero_mul]
    · have h : 1≤|y-x|/ε := (le_div_iff₀ hε).mpr (by simpa only [one_mul] using le_of_not_gt hNear)
      have hyF : f y=0 := max_eq_left (by linarith only [h])
      rw [hyF,mul_zero]
  let P : H →L[ℂ] H := cfc f R
  have hP : P≠0 := by
    intro h
    have he : cfc f R = cfc (fun _ : ℝ => 0) R := h.trans (cfc_const_zero ℝ R).symm
    have heq := eqOn_of_cfc_eq_cfc he hf.continuousOn continuous_const.continuousOn hR hx
    rw [hxF] at heq
    norm_num at heq
  have hLinear : cfc (fun y : ℝ => y-x) R = R - algebraMap ℝ (H →L[ℂ] H) x := by
    rw [cfc_sub (fun y : ℝ => y) (fun _ => x),cfc_id' ℝ R hR,cfc_const x R hR]
  have hZero : (R-algebraMap ℝ (H →L[ℂ] H) x)*P=0 := by
    change (R-algebraMap ℝ (H →L[ℂ] H) x)*cfc f R=0
    rw [←hLinear,←cfc_mul _ _ _ (by fun_prop) hf.continuousOn]
    exact (cfc_congr hProd).trans (cfc_const_zero ℝ R)
  obtain ⟨u,hu⟩ : ∃ u : H, P u≠0 := by
    by_contra! h
    apply hP
    ext u
    simpa only [zero_apply] using h u
  refine ⟨P u,hu,?_⟩
  have he := congrArg (fun Q : H →L[ℂ] H => Q u) hZero
  change R (P u)-(x:ℂ) • P u=0 at he
  exact sub_eq_zero.mp he

private theorem real_mem_bounded_spectrum_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (x : ℝ) :
    x∈spectrum ℝ R ↔ (x : ℂ)∈spectrum ℂ R := by
  rw [←hR.spectrumRestricts.image]
  constructor
  · rintro ⟨z,hz,hzRe⟩
    have he := hR.mem_spectrum_eq_re hz
    change z.re=x at hzRe
    rw [hzRe] at he
    exact he ▸ hz
  · intro hx
    exact ⟨(x : ℂ),hx,Complex.ofReal_re x⟩

/-- Original registered type, proved directly using the ordinary bounded
self-adjoint spectral calculus and the original two-sided resolvent. -/
theorem isolated_spectral_point_eigenvalue :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (A : H →ₗ.[ℂ] H),
    IsSelfAdjoint A → ∀ lam : ℝ, lam ∈ realSpectrum A →
    (∃ ε : ℝ, 0 < ε ∧ realSpectrum A ∩ Ioo (lam-ε) (lam+ε) = {lam}) →
      IsEigenvalue A lam := by
  intro H _ _ _ _ A hA lam hlam hIso
  obtain ⟨ε,hε,hIso⟩ := hIso
  let β := lam+ε/2
  have hβ : lam<β := by dsimp only [β]; linarith
  have hβr : IsResolventAt A (β:ℂ) := by
    by_contra h
    have hIn : β∈realSpectrum A ∩ Ioo (lam-ε) (lam+ε) :=
      ⟨h,by dsimp only [β]; exact ⟨by linarith,by linarith⟩⟩
    rw [hIso,mem_singleton_iff] at hIn
    exact hβ.ne hIn.symm
  obtain ⟨R,hRight,hLeft⟩ := hβr
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have hR := bounded_real_resolvent_selfAdjoint A hFormal β R hRight
  let x := (lam-β)⁻¹
  have hx : x≠0 := inv_ne_zero (sub_ne_zero.mpr hβ.ne)
  have hShift : β+x⁻¹=lam := by dsimp only [x]; rw [inv_inv]; ring
  have hxSpec : x∈spectrum ℝ R := by
    apply (real_mem_bounded_spectrum_iff R hR x).mpr
    by_contra hn
    have hxC : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx
    have h := bounded_resolvent_inverse_shift_of_notMem_spectrum A (β:ℂ) (x:ℂ) hxC R hRight hLeft hn
    rw [←Complex.ofReal_inv,←Complex.ofReal_add,hShift] at h
    exact hlam h
  have hReciprocal : ContinuousAt (fun y : ℝ => β+y⁻¹) x :=
    continuousAt_const.add (continuousAt_id.inv₀ hx)
  have hN : ∀ᶠ y in nhds x, β+y⁻¹ ∈ Ioo (lam-ε) (lam+ε) ∧ y≠0 := by
    have hF : (fun y : ℝ => β+y⁻¹) x ∈ Ioo (lam-ε) (lam+ε) := by
      change β+x⁻¹ ∈ Ioo (lam-ε) (lam+ε)
      rw [hShift]
      exact ⟨by linarith,by linarith⟩
    have hNear : ∀ᶠ y in nhds x, β+y⁻¹ ∈ Ioo (lam-ε) (lam+ε) :=
      hReciprocal.preimage_mem_nhds (isOpen_Ioo.mem_nhds hF)
    have hNoZero : ∀ᶠ y in nhds x, y≠0 :=
      isClosed_singleton.isOpen_compl.mem_nhds (show x∈({0}:Set ℝ)ᶜ from hx)
    exact hNear.and hNoZero
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hN
  have hIsoR (y : ℝ) (hy : y∈spectrum ℝ R) (hyB : y∈Ioo (x-δ) (x+δ)) : y=x := by
    have hyBall : y∈Metric.ball x δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hyB.1],by linarith only [hyB.2]⟩
    obtain ⟨his,hne⟩ := hBall hyBall
    have hyZ : β+y⁻¹∈realSpectrum A := by
      intro h
      have hh : IsResolventAt A ((β:ℂ)+(y:ℂ)⁻¹) := by
        rwa [←Complex.ofReal_inv,←Complex.ofReal_add]
      exact bounded_resolvent_inverse_notMem_spectrum A (β:ℂ) (y:ℂ)
        (Complex.ofReal_ne_zero.mpr hne) R hRight hLeft hh
          ((real_mem_bounded_spectrum_iff R hR y).mp hy)
    have hMem : β+y⁻¹∈realSpectrum A ∩ Ioo (lam-ε) (lam+ε) := ⟨hyZ,his⟩
    rw [hIso,mem_singleton_iff,←hShift] at hMem
    apply inv_injective
    linarith only [hMem]
  obtain ⟨v,hv,hvEig⟩ := bounded_isolated_eigenvector R hR x δ hδ hxSpec hIsoR
  obtain ⟨hDom,hValue⟩ := hRight v
  let w : A.domain := ⟨R v,hDom⟩
  let z : ℂ := (x:ℂ)
  have hz : z≠0 := Complex.ofReal_ne_zero.mpr hx
  have hRead : v=z⁻¹ • (w : H) := by
    change v=z⁻¹ • R v
    rw [hvEig,←show z=(x:ℂ) from rfl,smul_smul,inv_mul_cancel₀ hz,one_smul]
  let u : A.domain := z⁻¹ • w
  have hAu : A u=(lam:ℂ) • (u : H) := by
    have hEval : A w=v+(β:ℂ) • (w : H) := sub_eq_iff_eq_add.mp hValue
    have he : (u : H)=v := hRead.symm
    have hCost : z⁻¹ * (β:ℂ) * z = (β:ℂ) := by rw [mul_assoc,mul_comm (β:ℂ) z,←mul_assoc,inv_mul_cancel₀ hz,one_mul]
    have hZShift : z⁻¹+(β:ℂ)=(lam:ℂ) := by
      rw [show z=(x:ℂ) from rfl,←Complex.ofReal_inv,←Complex.ofReal_add,add_comm x⁻¹ β,hShift]
    change A.toFun (z⁻¹ • w) = (lam:ℂ) • (u : H)
    rw [map_smul,show A.toFun w = _ from hEval,he,smul_add,
      show (w : H)=z • v from hvEig,smul_smul,smul_smul,hCost,←add_smul,hZShift]
  have hu : (u : H) = v := hRead.symm
  have hV : v∈A.domain := hu ▸ u.property
  have he : (⟨v,hV⟩ : A.domain) = u := Subtype.ext hu.symm
  have hvE : v∈eigenspace A lam := (mem_eigenspace_iff A lam v).mpr
    ⟨hV,by rw [he,hAu,hu]⟩
  intro he
  rw [he,Submodule.mem_bot] at hvE
  exact hv hvE

end WP.V5.Spectral.IsolatedSpectralPointClassical

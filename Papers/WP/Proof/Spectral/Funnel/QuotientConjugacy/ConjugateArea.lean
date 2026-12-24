import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateMetric
import Papers.WP.Proof.Local.T0.PSLActionGeometry

/-! FULL actual Dirichlet area transport, including the entire quotient.
No numerical area or interior-only local equality replaces this statement. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Local WP.V5.Local.Representation MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

/-- Uses only the fixed actual quotient's ordinary injective-chart area
specification, and the independently proved hyperbolic-area invariance. -/
theorem conjugatePoint_measurePreserving (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (hGamma : QuotientGeometrySpecification Gamma) (hLambda : QuotientGeometrySpecification Lambda) :
    MeasurePreserving (conjugatePoint Gamma Lambda C hC) (area Gamma) (area Lambda) := by
  have hm:=measurable_conjugatePoint Gamma Lambda C hC
  rcases hGamma with ⟨_,_,_,_,hD,hI,hSurj,hArea⟩
  rcases hLambda with ⟨_,_,_,_,_,_,_,hAreaL⟩
  refine ⟨hm,?_⟩
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply hm hB]
  let s : Set ℍ:=dirichletDomain Gamma ∩ projection Gamma ⁻¹' (conjugatePoint Gamma Lambda C hC ⁻¹' B)
  have hs : MeasurableSet s:=hD.inter (hB.preimage (hm.comp (measurable_projection Gamma)))
  have hsI : InjOn (projection Gamma) s:=hI.mono inter_subset_left
  have hImage : projection Gamma '' s=conjugatePoint Gamma Lambda C hC ⁻¹' B := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz.2
    · intro hp
      have hpD : p∈projection Gamma '' dirichletDomain Gamma := by rw [hSurj]; trivial
      obtain ⟨z,hz,rfl⟩:=hpD
      exact ⟨z,⟨hz,hp⟩,rfl⟩
  have hG : area Gamma (conjugatePoint Gamma Lambda C hC ⁻¹' B)=volume s := by
    rw [←hImage]
    exact hArea s hs hsI
  have hsC : MeasurableSet ((fun z : ℍ => C • z) '' s):=
    (Homeomorph.smul C : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr hs
  have hsCI : InjOn (projection Lambda) ((fun z : ℍ => C • z) '' s) := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ hzw
    apply congrArg (fun z : ℍ => C • z)
    apply hsI hz hw
    apply (conjugatePointEquiv Gamma Lambda C hC).injective
    exact hzw
  have hImageL : projection Lambda '' ((fun z : ℍ => C • z) '' s)=B := by
    ext p
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact hz.2
    · intro hp
      let e:=conjugatePointEquiv Gamma Lambda C hC
      have hx : e.symm p∈projection Gamma '' dirichletDomain Gamma := by rw [hSurj]; trivial
      obtain ⟨z,hz,hze⟩:=hx
      have he : conjugatePoint Gamma Lambda C hC (projection Gamma z)=p := by
        change e (projection Gamma z)=p
        rw [hze,e.apply_symm_apply]
      refine ⟨C • z,⟨z,⟨hz,?_⟩,rfl⟩,he⟩
      change conjugatePoint Gamma Lambda C hC (projection Gamma z)∈B
      rw [he]
      exact hp
  have hL : area Lambda B=volume ((fun z : ℍ => C • z) '' s) := by
    rw [←hImageL]
    exact hAreaL _ hsC hsCI
  calc
    _=volume s := hG
    _=volume ((fun z : ℍ => C • z) '' s) := by
      change volume s=volume (C • s)
      exact (measure_smul (volume : Measure ℍ) C s).symm
    _=area Lambda B := hL.symm

end WP.V5.Spectral.QuotientConjugacyProof

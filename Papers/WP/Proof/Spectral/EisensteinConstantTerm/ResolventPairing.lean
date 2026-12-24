import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The conjugate resolvent pairing for the original densely defined
self-adjoint graph is computed directly on its operator domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate InnerProductSpace

namespace WP.V5.Task2.CriticalMoving.PartialSpectral

/-- The bounded inverse of a symmetric partial operator at a conjugate
parameter acts on the first entry of the inner product by adjunction. -/
theorem partialResolvent_inner_conj
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : V →ₗ.[ℂ] V) (hA : IsSelfAdjoint A) (z : ℂ)
    (hz : IsResolventAt A z) (hz' : IsResolventAt A (conj z)) (f g : V) :
    ⟪partialResolvent A (conj z) f,g⟫_ℂ = ⟪f,partialResolvent A z g⟫_ℂ := by
  let x := partialResolvent A (conj z) f
  let y := partialResolvent A z g
  obtain ⟨hx,hFx⟩ := partialResolvent_right A (conj z) hz' f
  obtain ⟨hy,hGy⟩ := partialResolvent_right A z hz g
  let u : A.domain := ⟨x,hx⟩
  let v : A.domain := ⟨y,hy⟩
  have hF : A u-conj z • x=f := hFx
  have hG : A v-z • y=g := hGy
  have hSym := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hSym
  have hInner : ⟪A u,y⟫_ℂ = ⟪x,A v⟫_ℂ := hSym u v
  change ⟪x,g⟫_ℂ = ⟪f,y⟫_ℂ
  rw [←hF,←hG,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_conj,hInner]

end WP.V5.Task2.CriticalMoving.PartialSpectral

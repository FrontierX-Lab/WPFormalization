import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualRadon.Uniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualRadon
open WP.External CriticalCountProof CriticalMeanSource

/-- Reuse an existing positive Radon characterization with any independently
constructed actual extension. The measure itself, its endpoint mass, local
finiteness and support are preserved. No measure-existence claim is made. -/
def rebase_realization {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (V : ActualExceptionalRealization G H A b) (E : ActualWeightedExtension G H A b) :
    ActualExceptionalRealization G H A b where
  extension := E
  eta := V.eta
  locallyFinite := V.locallyFinite
  regular := V.regular
  supported := V.supported
  weighted := by
    intro ξ hξ
    obtain ⟨hi,hv⟩ := V.weighted ξ hξ
    refine ⟨hi,?_⟩
    rw [actual_extensions_agree_smooth E V.extension 3 (by omega) ξ hξ.1,
      actual_extensions_agree_smooth E V.extension 2 (by omega) ξ hξ.1,
      actual_extensions_agree_smooth E V.extension 1 le_rfl ξ hξ.1]
    exact hv

@[simp] theorem rebase_realization_extension {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (V : ActualExceptionalRealization G H A b) (E : ActualWeightedExtension G H A b) :
    (rebase_realization V E).extension=E := rfl

@[simp] theorem rebase_realization_eta {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump}
    (V : ActualExceptionalRealization G H A b) (E : ActualWeightedExtension G H A b) :
    (rebase_realization V E).eta=V.eta := rfl

end WP.V5.Spectral.ActualRadon

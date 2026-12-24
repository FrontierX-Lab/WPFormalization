import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! Exact original native021 Gauss--Bonnet area, before any actual-model
transport. ENNReal area is retained, with no infinity.toReal conversion. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.FunnelCoreAreaProof
open Set MeasureTheory WP.V5.Spectral

lemma native_pants_negativeEuler {x : Fin 1→ℝ} (B : HuangBorderedSurface.{u,v} 0 2 1 x) :
    B.model.negativeEuler=1 := by
  have hb : B.model.boundaries=1 := by
    have h := Fintype.card_congr B.boundaryIndex
    simpa only [Fintype.card_fin] using h.symm
  have he := B.model.euler_eq
  rw [B.genus_eq,B.cusps_eq,hb] at he
  omega

lemma native_pants_area {x : Fin 1→ℝ} (B : HuangBorderedSurface.{u,v} 0 2 1 x) :
    B.model.surface.area univ=ENNReal.ofReal (2*Real.pi) := by
  rw [B.model.gauss_bonnet,native_pants_negativeEuler]
  norm_num

end WP.V5.Spectral.FunnelCoreAreaProof

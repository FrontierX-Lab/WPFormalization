import Papers.WP.Proof.Local.PositiveGenusNativeEnvelope.Fibre
import Papers.WP.Proof.Local.PositiveGenusStarCount.Carriers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Local.PositiveEnvelope
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.PositiveStarCount WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.Geometry.HyperbolicCusps

/-- A finite uniform constant precedes ALL actual source surfaces/records.
It comes from the real native packing estimate and independently proved
Gauss--Bonnet type and physical half-side perimeter bounds. -/
theorem uniform_bounded_positive_record_fibre (R : ℝ) (hR : 0≤R)
    (K M : ℕ) (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ≥0∞,C≠∞ ∧∀(B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
      (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
      (n : ℕ) (beta : Fin n≃ParabolicCuspClass l.group)
      (q : PositiveStars B hc l beta K M W),
      starFibre B hc l beta h R 2 (fun _=>1) q.val≤C := by
  obtain ⟨M_R,hM⟩:=uniform_actual_record_fibre_envelope.{u,v} R hR
  let C : ℝ≥0∞:=(M_R:ℝ≥0∞)^2*
    (ENNReal.ofReal (2*Real.pi*(3*M+2*K))+ENNReal.ofReal ((2*K*W)*Real.sinh (R/2)))
  have hC : C≠∞:=ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
  refine ⟨C,hC,?_⟩
  intro B hc h l n beta q
  have hp:=hM B hc h l n beta q.val 2 (fun _=>1) measurable_const 1 (fun _=>le_rfl)
  simp only [mul_one] at hp
  apply hp.trans
  apply mul_le_mul_right
  apply add_le_add
  · exact actual_record_native_area_le B hc l beta q.val K M
      q.property.1 q.property.2.2.2.1 q.property.2.2.2.2
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (actual_record_perimeter_le B hc l beta q.val K W hW q.property.1 q.property.2.1)
      (Real.sinh_nonneg_iff.mpr (div_nonneg hR (by norm_num)))

/-- The SAME finite bound for the ORIGINAL physical carrier frame integral.
The carrier/native fibre identity is a proved existing producer. -/
theorem uniform_bounded_positive_physical_carrier_fibre (R : ℝ) (hR : 0≤R)
    (K M : ℕ) (W : ℝ) (hW : 0≤W) :
    ∃C : ℝ≥0∞,C≠∞ ∧∀(B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
      (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
      (n : ℕ) (beta : Fin n≃ParabolicCuspClass l.group) (SP : SupportingPieceClassics B hc)
      (Y : PositiveCarriers B hc l beta SP K M W),
      physicalCarrierFibre B hc h SP R 2 (fun _=>1) Y.val≤C := by
  obtain ⟨C,hC,hbound⟩:=uniform_bounded_positive_record_fibre.{u,v} R hR K M W hW
  refine ⟨C,hC,?_⟩
  intro B hc h l n beta SP Y
  have he:=carrierNativeFibre_eq_physical B hc h l beta SP R 2 (fun _=>1) measurable_const Y.val
  exact he ▸ hbound B hc h l n beta (positiveCarrierStarKey B hc l beta SP Y)

end WP.V5.Local.PositiveEnvelope

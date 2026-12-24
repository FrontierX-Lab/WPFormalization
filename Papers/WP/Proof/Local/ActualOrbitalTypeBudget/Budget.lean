import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Root
import Papers.WP.Proof.External.SourceIdentifiedIntrinsicFibre

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalTypeBudget
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
/-- Literal actual filling weights give a nonnegative normalized root
average for a nonnegative test. This is a definition-level integral fact,
not an assumed WP-L1 or mean conclusion. -/
theorem rootAverage_nonnegative
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (x:PositiveLengths r) (f:ℝ→ℝ) (T:ℝ)
    (hNonneg:∀z,0≤f z) : 0≤rootAverage M D st c x f T:=by
  unfold rootAverage
  dsimp only
  split_ifs
  · unfold huangCarrierFibre
    split_ifs
    · apply div_nonneg
      · exact integral_nonneg (fun _Y=>intrinsic_orbital_nonneg _ f T hNonneg)
      · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · exact le_rfl

/-- The existing actual intrinsic support theorem supplies the literal
source complexity budget; no support/count estimate is assumed as a field. -/
theorem rootAverage_zero_of_complexity
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ)
    (hf:HuangTest f T B)
    (hout:⌊2*T/Real.pi⌋₊+2<2*D.genus c+D.boundaryCount c) :
    rootAverage M D st c x f T=0:=by
  unfold rootAverage
  dsimp only
  split_ifs with hk
  · let k:=Fintype.card (CarrierSide D c)
    let L:Fin k≃CarrierSide D c:=(Fintype.equivFin (CarrierSide D c)).symm
    have hcomp:⌊2*T/Real.pi⌋₊+1≤carrierComplexity (D.genus c) (cuspCount D c) k:=by
      have hb:=carrier_boundaryCount D c L
      unfold carrierComplexity
      omega
    have hcr:(⌊2*T/Real.pi⌋₊:ℝ)+1≤(carrierComplexity (D.genus c) (cuspCount D c) k:ℝ):=by
      exact_mod_cast hcomp
    have hlarge:2*T/Real.pi<(carrierComplexity (D.genus c) (cuspCount D c) k:ℝ):=
      (Nat.lt_floor_add_one (2*T/Real.pi)).trans_le hcr
    obtain ⟨_K,_hK,hreg⟩:=Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 Slices M N
    exact ((hreg (D.genus c) (cuspCount D c) k
      (carrier_boundaryCount D c L ▸st c) hk f T B hf).2
      (fun i=>x.val (edgeOf D c L i)) (fun i=>x.property (edgeOf D c L i))).2.2.2 hlarge
  · rfl

end WP.V5.OrbitalTypeBudget

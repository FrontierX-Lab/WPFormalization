import Papers.WP.Proof.Local.ActualOrbitalSlotAverage.Covariance
import Papers.WP.Proof.Local.CutLabellingCovariance.Sides
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalClass
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalSlotAverage WP.V5.CutLabCovariance
/-- Pure dependent-parameter congruence of the literal actual normalized
fibre, with no geometric naturality or equality premise hidden in a record. -/
theorem fibre_type_congr
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G)
    (h0 h1 a0 a1 k:ℕ) (hh:h0=h1) (ha:a0=a1)
    (st0:WP.Stable h0 (a0+k)) (st1:WP.Stable h1 (a1+k))
    (x y:Fin k→ℝ) (hxy:x=y) (f:ℝ→ℝ) (T:ℝ) :
    huangCarrierFibre G M h0 a0 k st0 x f T=
      huangCarrierFibre G M h1 a1 k st1 y f T:=by
  subst h1
  subst a1
  subst y
  rfl

/-- The SAME actual weighted AH average transports through a WHOLE cut
isomorphism, including original cusp labels and every loop-side flip.
No tuple I_f identity or arbitrary root invariance is used. -/
theorem isomorphism_root_weight
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} {D E:MulticurveCutData n r} (I:D.Isomorphism E)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (k:ℕ) (lab:Fin k≃CarrierSide D c) (hk:1≤k)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    D.volumeProduct G x.val*rootAverage M D st c x f T=
      E.volumeProduct G x.val*rootAverage M E (I.stable st) (I.vertexEquiv c) x f T :=by
  let L:Fin k≃CarrierSide E (I.vertexEquiv c):=moveLab I c lab
  have ha:cuspCount D c=cuspCount E (I.vertexEquiv c):=by
    have h:=I.boundaryCount_eq c
    rw [carrier_boundaryCount D c lab,carrier_boundaryCount E (I.vertexEquiv c) L] at h
    omega
  have hx:(fun i=>x.val (edgeOf D c lab i))=
      (fun i=>x.val (edgeOf E (I.vertexEquiv c) L i)):=rfl
  have hAvg:=fibre_type_congr M (D.genus c) (E.genus (I.vertexEquiv c))
    (cuspCount D c) (cuspCount E (I.vertexEquiv c)) k (I.genus_eq c).symm ha
    (carrier_boundaryCount D c lab ▸st c)
    (carrier_boundaryCount E (I.vertexEquiv c) L ▸I.stable st (I.vertexEquiv c))
    (fun i=>x.val (edgeOf D c lab i)) (fun i=>x.val (edgeOf E (I.vertexEquiv c) L i)) hx f T
  calc
    _ = D.volumeProduct G x.val*huangCarrierFibre G M (D.genus c) (cuspCount D c) k
        (carrier_boundaryCount D c lab ▸st c) (fun i=>x.val (edgeOf D c lab i)) f T:=
      root_volume_average_lab W0 Slices M N D st c k lab hk x f T B hf
    _ = E.volumeProduct G x.val*huangCarrierFibre G M (E.genus (I.vertexEquiv c))
        (cuspCount E (I.vertexEquiv c)) k
        (carrier_boundaryCount E (I.vertexEquiv c) L ▸I.stable st (I.vertexEquiv c))
        (fun i=>x.val (edgeOf E (I.vertexEquiv c) L i)) f T:=
      congrArg₂ (fun a b:ℝ=>a*b)
        (I.volumeProduct_eq G x.val (fun i=>(x.property i).le) st) hAvg
    _ = _ :=(root_volume_average_lab W0 Slices M N E (I.stable st)
      (I.vertexEquiv c) k L hk x f T B hf).symm

end WP.V5.OrbitalClass

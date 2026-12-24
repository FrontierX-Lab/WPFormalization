import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Root
import Papers.WP.Proof.Local.ActualRootedSlotExpansion.Labels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalSlotAverage
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
/-- The actual normalized root average is independent of a COMPLETE
physical labelling after multiplying by its original WP volume. This is
proved through the SAME actual root integral, including zero-volume cases;
no positive-volume or arbitrary G permutation premise is added. -/
theorem root_average_weighted_lab
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (k:ℕ) (lab:Fin k≃CarrierSide D c) (hk:1≤k)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)*
        rootAverage M D st c x f T=
      wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)*
        huangCarrierFibre G M (D.genus c) (cuspCount D c) k
          (carrier_boundaryCount D c lab ▸st c) (fun i=>x.val (edgeOf D c lab i)) f T :=by
  have hCard:Fintype.card (CarrierSide D c)=k:=
    (Fintype.card_congr lab.symm).trans (Fintype.card_fin k)
  subst k
  obtain ⟨F,hF⟩:=exists_cut_component_orbitals W0 Slices M N D st
  let L:Fin (Fintype.card (CarrierSide D c))≃CarrierSide D c:=ActualSlots.canonicalLab D c
  obtain ⟨e0,_h0,h0⟩:=actual_root_wp_integrals W0 Slices M N D st F
    (fun c hp=>((hF c).2.2 hp).2) c _ L hk x
  obtain ⟨e1,_h1,h1⟩:=actual_root_wp_integrals W0 Slices M N D st F
    (fun c hp=>((hF c).2.2 hp).2) c _ lab hk x
  have hAvg:rootAverage M D st c x f T=
      huangCarrierFibre G M (D.genus c) (cuspCount D c) _
        (carrier_boundaryCount D c L ▸st c) (fun i=>x.val (edgeOf D c L i)) f T:=by
    unfold rootAverage
    dsimp only
    split_ifs with hh
    · rfl
    · exact (hh (lt_of_lt_of_le Nat.zero_lt_one hk)).elim
  calc
    _ = wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)*
        huangCarrierFibre G M (D.genus c) (cuspCount D c) _
          (carrier_boundaryCount D c L ▸st c) (fun i=>x.val (edgeOf D c L i)) f T:=
      congrArg (fun z=>wpVolume G (D.genus c) (D.boundaryCount c)
        (D.boundaryLengths x.val c)*z) hAvg
    _ = _ :=(h0 f T B hf).2.2.symm.trans (h1 f T B hf).2.2

/-- The COMPLETE physical volume product, hence the exact actual cut
integrand, is independent of the same complete root labels. -/
theorem root_volume_average_lab
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (k:ℕ) (lab:Fin k≃CarrierSide D c) (hk:1≤k)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    D.volumeProduct G x.val*rootAverage M D st c x f T=
      D.volumeProduct G x.val*huangCarrierFibre G M (D.genus c) (cuspCount D c) k
        (carrier_boundaryCount D c lab ▸st c) (fun i=>x.val (edgeOf D c lab i)) f T :=by
  let V (d:Fin D.components):=wpVolume G (D.genus d) (D.boundaryCount d)
    (D.boundaryLengths x.val d)
  have hv: D.volumeProduct G x.val=V c*∏d∈Finset.univ.erase c,V d:=
    (Finset.mul_prod_erase Finset.univ V (Finset.mem_univ c)).symm
  have he:=root_average_weighted_lab W0 Slices M N D st c k lab hk x f T B hf
  have hm:=congrArg (fun z=>z*∏d∈Finset.univ.erase c,V d) he
  rw [hv]
  change (V c*∏d∈Finset.univ.erase c,V d)*rootAverage M D st c x f T=
    (V c*∏d∈Finset.univ.erase c,V d)*_
  calc
    _ = (V c*rootAverage M D st c x f T)*(∏d∈Finset.univ.erase c,V d):=by ring
    _ = _ :=hm
    _ = _ :=by ring

end WP.V5.OrbitalSlotAverage

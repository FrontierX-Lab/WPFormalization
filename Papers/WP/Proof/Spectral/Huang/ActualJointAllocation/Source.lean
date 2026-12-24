import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Integrated
import Papers.WP.Proof.Local.TwoRootKernelFold.Volumes

/-! Literal two actual AH root averages on the common cusp-first source
vectors. Zero-volume fibres are handled by weighted equalities, without
dividing or replacing AH by a tuple fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.OrbitalSlotAverage WP.V5.AHJointKernel
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- The complete volume occurs once under both independent physical
root labellings. The other average is always an outer scalar. -/
theorem pair_volume_average_lab {n r k1 k2:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c d:Fin D.components)
    (L:Fin k1≃CarrierSide D c) (Q:Fin k2≃CarrierSide D d) (hk1:1≤k1) (hk2:1≤k2)
    (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    D.volumeProduct G x.val*rootAverage M D st c x f T*rootAverage M D st d x q S=
      D.volumeProduct G x.val*
        huangCarrierFibre G M (D.genus c) (cuspCount D c) k1
          (carrier_boundaryCount D c L ▸st c) (fun i=>x.val (edgeOf D c L i)) f T*
        huangCarrierFibre G M (D.genus d) (cuspCount D d) k2
          (carrier_boundaryCount D d Q ▸st d) (fun i=>x.val (edgeOf D d Q i)) q S:=by
  have h0:=root_volume_average_lab W0 Slices M N D st c k1 L hk1 x f T B hf
  have h1:=root_volume_average_lab W0 Slices M N D st d k2 Q hk2 x q S C hq
  calc
    _=(D.volumeProduct G x.val*huangCarrierFibre G M (D.genus c) (cuspCount D c) k1
        (carrier_boundaryCount D c L ▸st c) (fun i=>x.val (edgeOf D c L i)) f T)*
        rootAverage M D st d x q S:=by rw [h0]
    _=(D.volumeProduct G x.val*rootAverage M D st d x q S)*
        huangCarrierFibre G M (D.genus c) (cuspCount D c) k1
          (carrier_boundaryCount D c L ▸st c) (fun i=>x.val (edgeOf D c L i)) f T:=by ring
    _=_:=by rw [h1];ring

include W0 Slices N in
/-- The actual independent AH kernel uses the TWO literal prefix/suffix
source blocks of ONE original physical edge vector. -/
theorem independent_pair_source_value {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (st:∀c,WP.Stable (((twoRootSkeleton p e).cutData a.1 a.2).genus c)
      (((twoRootSkeleton p e).cutData a.1 a.2).boundaryCount c))
    (hk1:1≤k1) (hk2:1≤k2) (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    let E:=(twoRootSkeleton p e).cutData a.1 a.2
    independentOrbitalKernel M p a e x f q T S=
      ENNReal.ofReal (E.volumeProduct G x.val*
        huangCarrierFibre G M (a.1 (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)) k1
          (independent_first_boundary_count p e a.1 a.2 ▸st _)
          (firstSourceLengths p (positiveLengthEquiv e.symm x)).val f T*
        huangCarrierFibre G M (a.1 (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)) k2
          (independent_second_boundary_count p e a.1 a.2 ▸st _)
          (secondSourceLengths p (positiveLengthEquiv e.symm x)).val q S):=by
  dsimp only
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have h:=pair_volume_average_lab W0 Slices M N E st (selectedRoots p 0) (selectedRoots p 1)
    (independentFirstLab p e a.1 a.2) (independentSecondLab p e a.1 a.2) hk1 hk2 x f q T S B C hf hq
  rw [←independent_first_source_vector p e a.1 a.2 x,
    ←independent_second_source_vector p e a.1 a.2 x] at h
  rw [independentOrbitalKernel,dite_eq_left st]
  exact congrArg ENNReal.ofReal h

/-- Connectivity of the genuine coloured skeleton forces BOTH physical
root catalogues nonempty, independently of genus/cusp assignments. -/
theorem connected_root_degrees_pos {k1 k2:ℕ} (p:SlotPattern (k1+k2))
    (hConn:(twoRootSkeleton p (Equiv.refl _)).Connected):1≤k1 ∧ 1≤k2:=by
  let E:=(twoRootSkeleton p (Equiv.refl _)).cutData (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)
  have h01:selectedRoots p 0≠selectedRoots p 1:=fun hh=>(by decide:(0:Fin 2)≠1)
    ((selectedRoots_injective p) hh)
  exact ⟨root_lab_pos E hConn _ _ h01.symm (independentFirstLab p (Equiv.refl _) _ _),
    root_lab_pos E hConn _ _ h01 (independentSecondLab p (Equiv.refl _) _ _)⟩

end WP.V5.AHJointAllocation

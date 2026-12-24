import Papers.WP.Proof.Local.ActualOrbitalClassAssignment.Isomorphism

/-! True TWO-root AH covariance. The full volume appears once: weighted
single-root equalities are used with the other average as an outer scalar.
No squared volume, positive-mass assumption or arbitrary moduli permutation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointKernel
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalClass

/-- SAME full physical volume and both actual M averages transport through
one WHOLE cut isomorphism, with each complete physical label catalogue.
Signed tests and zero-volume fibres are retained without cancellation. -/
theorem isomorphism_pair_weight
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M) {n r:ℕ} {D E:MulticurveCutData n r}
    (I:D.Isomorphism E) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c d:Fin D.components) (k1 k2:ℕ)
    (labC:Fin k1≃CarrierSide D c) (labD:Fin k2≃CarrierSide D d)
    (hk1:1≤k1) (hk2:1≤k2) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    D.volumeProduct G x.val*rootAverage M D st c x f T*rootAverage M D st d x q S=
      E.volumeProduct G x.val*rootAverage M E (I.stable st) (I.vertexEquiv c) x f T*
        rootAverage M E (I.stable st) (I.vertexEquiv d) x q S:=by
  have hC:=isomorphism_root_weight W0 Slices M N I st c k1 labC hk1 x f T B hf
  have hD:=isomorphism_root_weight W0 Slices M N I st d k2 labD hk2 x q S C hq
  have hV:=I.volumeProduct_eq G x.val (fun i=>(x.property i).le) st
  calc
    _=(E.volumeProduct G x.val*rootAverage M E (I.stable st) (I.vertexEquiv c) x f T)*
        rootAverage M D st d x q S:=by rw [hC]
    _=(D.volumeProduct G x.val*rootAverage M D st d x q S)*
        rootAverage M E (I.stable st) (I.vertexEquiv c) x f T:=by rw [hV];ring
    _=(E.volumeProduct G x.val*rootAverage M E (I.stable st) (I.vertexEquiv d) x q S)*
        rootAverage M E (I.stable st) (I.vertexEquiv c) x f T:=by rw [hD]
    _=_:=by ring

end WP.V5.AHJointKernel

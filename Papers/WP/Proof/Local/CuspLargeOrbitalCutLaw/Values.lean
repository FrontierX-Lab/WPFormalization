import Papers.WP.Proof.Local.ActualStarOrbitalValues.Nonnegative
import Papers.WP.Proof.Local.CuspLargeOrbitalCutLaw.Area
import Papers.WP.Proof.Spectral.Huang.CutOrbitalIntegration.ActualPiece
import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Ordered
import Papers.WP.Proof.Local.ActualFillingAreaCap.Single
import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity

/-! OWN zero-positive-slot/closed-root exclusion for SAME actual components.
No k>=1 intrinsic-fibre input is extended to the empty-boundary branch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.CuspLargeOrbital
open WP.V5.StarOrbitalValues
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.WindowRecords WP.V5.RootedWindows
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.Representation
open WP.V5.StarOrbitalCut WP.V5.CutOrbitalIntegration
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- For a nonnegative test the joint scalar is the sum of actual NN root
values for ALL cut orders, including the empty cut. The only additional restriction is the SAME actual ambient area >4T,
which the next source consumer derives from total complexity 2g+n. The zero-slot
case is supplied by an OWN actual area argument, not by the k>=1 classical
intrinsic-fibre leaf. -/
theorem star_value_nn_is_actual_area
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hZero:∀c,¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0)
    (hPoint:∀c,(∃i,i∉zeroSlots D c) →
      ∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
        ∃(q:MarkedCarrierPoint W0)(C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage q.representation).val.group)
    (hValue:∀c,(∃i,i∉zeroSlots D c) →
      ∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
        (q:MarkedCarrierPoint W0)(C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage q.representation).val.group →
        F c f T (Quot.mk _ t)=huangFillingOrbital (q.surface Slices M) f T)
    (K:∀p:ActualPoint A hcA beta D W,
      PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
    (hK:PointwiseReindexedFamily A hcA beta D W W0 Slices st K)
    (hg:WP.Stable g n) (p:ActualPoint A hcA beta D W)
    (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (_hT:0≤T)
    (hArea:4*T<((A.model g n p.1).surface.area univ).toReal) :
    ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T
      ⟨actualLengths A hcA beta D W p,K p⟩)=
      ∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,
          (actualDescriptor A hcA beta D W p).edgeVertex (e,b)=c),
        ENNReal.ofReal (let Q:=actualPiece A hcA beta D W p c
          ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
            ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
              Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
                Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2)) :=by
  classical
  by_cases hr:r=0
  · have hZeroSum:starCutOrbitalSum W0 Slices D st F f T
        ⟨actualLengths A hcA beta D W p,K p⟩=0:=by
      unfold starCutOrbitalSum
      apply Finset.sum_eq_zero
      intro c _
      apply hZero c
      intro hp
      obtain ⟨e,_he⟩:=(positive_slot_iff_halfside D c).mp hp
      have hh:=e.1.isLt
      omega
    rw [hZeroSum,ENNReal.ofReal_zero]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    have hStar:∀e:Fin r,∃b:Fin 2,
        (actualDescriptor A hcA beta D W p).edgeVertex (e,b)=c:=
      (Finset.mem_filter.mp hc).2
    exact zero_ordered_orbital_nn W0 (A.model g n p.1) (hcA g n p.1)
      (SB.regularity g n hg p.1) (chosenSourceLift (A.model g n p.1).surface)
      (beta p.1) ⟨p.2.val,c,hStar⟩ hr f T
      hArea
  · rw [positive_star_value_is_actual A hcA W0 Slices M N D W beta st F
      hPoint hValue K hK p (Nat.pos_of_ne_zero hr) f T]
    apply ENNReal.ofReal_sum_of_nonneg
    intro c _
    exact WP.V5.OrbitalOrderedNN.literal_orbital_nonnegative
      (actualPiece A hcA beta D W p c).model
      (actualPiece A hcA beta D W p c).boundary f T hf

end WP.V5.CuspLargeOrbital

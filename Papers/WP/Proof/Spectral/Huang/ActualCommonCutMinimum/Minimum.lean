import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Weights
import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Converse

/-! Every genuine actual finite-cut component, without a star hypothesis:
the whole primitive/repetition orbital is the ORIGINAL ambient nonsimple
minimum-image sum. This is a finite variable-weight bijection, not an
isometry inferred from equal images or a tuple/AH identification. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.AHCommonMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.CarrierSourceExistence
open WP.V5.CutFillingPrimitive WP.V5.NSSecond
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.OriginalBD FiniteCut.IntrinsicBoundary
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
attribute [local instance] cutDiscrete cutFree
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hz:z∈cutOpen l.group F)

/-- Full finite AH projection for ANY genuine source cut, all real cutoffs
and signed tests. No all-edge incidence, predefined carrier record, desired
primitive bijection or numerical estimate is supplied. -/
theorem sourcePiece_orbital_eq_ambient_minimum
    {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
    {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (h:DeckRegularity B.surface) (f:ℝ→ℝ) (T:ℝ):
    let Q:=sourcePiece B hc l
      (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
    (∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
      primitiveWeight Q.model f T alpha)=
    ∑gamma∈(B.curves.short T).filter (fun gamma=>¬SimpleTrace B gamma ∧
      MinimalCarrierImage B gamma (Q.point '' intrinsicInterior Q.model)),
      primitiveWeight B f T gamma:=by
  dsimp only
  let Q:=sourcePiece B hc l
    (intrinsicPiece l.group F z hz (source_lift_finite_area B.surface hc l) hs hd)
  apply Finset.sum_bij (fun alpha _ha=>Q.primitiveProjection alpha)
  · intro alpha ha
    obtain ⟨haT,hFF⟩:=Finset.mem_filter.mp ha
    obtain ⟨hNS,hMin⟩:=(sourcePiece_fullFilling_iff_minimum B hc l F hs hd z hz W0 h alpha).mp hFF
    refine Finset.mem_filter.mpr ⟨?_,hNS,hMin⟩
    apply (B.curves.mem_short T _).mpr
    change B.curves.length (Q.primitiveProjection alpha)≤T
    rw [Q.length_preserved alpha]
    exact (Q.model.curves.mem_short T alpha).mp haT
  · intro alpha ha delta hd0 he
    obtain ⟨hNS,_hMin⟩:=(sourcePiece_fullFilling_iff_minimum B hc l F hs hd z hz W0 h alpha).mp
      (Finset.mem_filter.mp ha).2
    obtain ⟨hNSd,_hMinD⟩:=(sourcePiece_fullFilling_iff_minimum B hc l F hs hd z hz W0 h delta).mp
      (Finset.mem_filter.mp hd0).2
    have hA:=sourcePiece_nonsimple_interior B hc l F hs hd z hz alpha hNS
    have hD:=sourcePiece_nonsimple_interior B hc l F hs hd z hz delta hNSd
    exact sourcePiece_projection_injOn_interior B hc l F hs hd z hz hA hD he
  · intro gamma hg
    obtain ⟨hgT,hNS,hMin⟩:=Finset.mem_filter.mp hg
    obtain ⟨alpha,ha⟩:=Q.lift_interior gamma hMin.1
    have hNSa:¬SimpleTrace B (Q.primitiveProjection alpha):=ha.symm ▸ hNS
    have hMinA:MinimalCarrierImage B (Q.primitiveProjection alpha)
        (Q.point '' intrinsicInterior Q.model):=ha.symm ▸ hMin
    have hFF:FullFilling Q.model Q.boundary alpha:=
      (sourcePiece_fullFilling_iff_minimum B hc l F hs hd z hz W0 h alpha).mpr ⟨hNSa,hMinA⟩
    refine ⟨alpha,Finset.mem_filter.mpr ⟨?_,hFF⟩,ha⟩
    apply (Q.model.curves.mem_short T alpha).mpr
    change Q.model.curves.length alpha≤T
    rw [←Q.length_preserved alpha,ha]
    exact (B.curves.mem_short T gamma).mp hgT
  · intro alpha _ha
    simp only [primitiveWeight,Q.length_preserved alpha]
    rfl

end WP.V5.AHCommonMinimum

import Papers.WP.Proof.Local.ActualStarOrbitalValues.Nonnegative
import Papers.WP.Proof.Local.StarOrbitalCutLaw.Law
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
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.StarOrbitalValues
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.WindowRecords WP.V5.RootedWindows
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.Representation
open WP.V5.StarOrbitalCut WP.V5.CutOrbitalIntegration
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- Literal actual ordered cuts of descriptor D, each counted ONCE, and
EVERY actual all-edge-incident root. The summands are the full physical
unoriented primitive-times-repetition filling orbitals on those SAME pieces.
No moduli-valued choice or arbitrary selected root enters this definition. -/
def actualStarShapeSum
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (f:ℝ→ℝ) (T:ℝ) (X:G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=by
  classical
  exact ∑'sigma:Window (A.model g n X) r W,
    if Nonempty (MulticurveCutData.Isomorphism
      (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma) D)
    then ∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,
        (descriptor (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) (beta X) sigma).edgeVertex (e,b)=c),
      ENNReal.ofReal (let Q:=piece (A.model g n X) (hcA g n X) (chosenSourceLift (A.model g n X).surface) (beta X) sigma c;
        ∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
          ∑nu∈Finset.Icc 1 ⌊T/Q.model.curves.length alpha⌋₊,
            Q.model.curves.length alpha*f ((nu:ℝ)*Q.model.curves.length alpha)/
              Real.sinh ((nu:ℝ)*Q.model.curves.length alpha/2))
    else 0

/-- The original actual ordered-root AH sum is measurable and satisfies
same-G WP cutting with the exact full orientation index, unnormalized child
WP product and ONE physical Jacobian. ONE actual F is produced before ALL
tests; its temporary pointwise representatives remain proof-local. The only
new numerical condition is the stated actual large-area regime needed for
the zero-edge/closed-root branch. No ambient carrier grouping, slot k!,
expectation limit or additional classical result is asserted here. -/
theorem exists_actual_star_shape_orbital_law
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hg:WP.Stable g n) (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1)) (h20:(g,n)≠(2,0))
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑c,D.genus c)+r+1=g+D.components) :
    ∃F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ,
      (∀c,
        (¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0) ∧
        (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F c f T)) ∧
        ((∃i,i∉zeroSlots D c) →
          (∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
            ∃(p:MarkedCarrierPoint W0)(C:PSL2),
              t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
                (markedImage p.representation).val.group) ∧
          ∀(f:ℝ→ℝ)(T:ℝ)
            (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
            (p:MarkedCarrierPoint W0)(C:PSL2),
            t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
              (markedImage p.representation).val.group →
            F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)) ∧
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →(∀x,0≤f x) →0≤T →
        2*T/Real.pi+2<(g:ℝ) →
        Measurable (actualStarShapeSum A hcA D W beta f T) ∧
        Measurable (fun x:GenuineChildCut.PositiveLengths r=>
          ∫⁻Y:PieceTuple (G:=G) D x.val,
            ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T ⟨x,Y⟩) ∂pieceWP (G:=G) D x.val) ∧
        (∫⁻X,actualStarShapeSum A hcA D W beta f T X
          ∂G.wpMeasure g n (fun _=>0))=
        (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹ *
          ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤W},
            (∫⁻Y:PieceTuple (G:=G) D x.val,
              ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T ⟨x,Y⟩) ∂pieceWP (G:=G) D x.val) *
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=by
  obtain ⟨F,K,hF,hK,hLaw⟩:=exists_actual_star_cut_orbital_law
    A hcA W0 Slices M N D W beta st hg hLabels h11 h20 hConnected hEuler
  refine ⟨F,hF,?_⟩
  intro f T B hf hNonneg hT hLarge
  have hActual:trueShapeSum A hcA beta D W W0 Slices st K
      (fun t=>ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T t))=
      actualStarShapeSum A hcA D W beta f T:=by
    funext X
    unfold trueShapeSum actualStarShapeSum
    apply tsum_congr
    intro sigma
    split_ifs with hi
    · exact star_value_nn_is_actual A hcA W0 Slices M N D W beta st F
        (fun c=>(hF c).1)
        (fun c hp=>((hF c).2.2 hp).1)
        (fun c hp=>((hF c).2.2 hp).2)
        K hK hg ⟨X,sigma,hi⟩ f T hNonneg hT hLarge
    · rfl
  have hOut:=hLaw f T B hf
  rw [hActual] at hOut
  exact hOut

end WP.V5.StarOrbitalValues

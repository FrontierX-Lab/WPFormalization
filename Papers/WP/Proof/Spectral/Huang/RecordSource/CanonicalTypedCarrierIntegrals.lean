import Papers.WP.Proof.Local.DisjointCarriers.CanonicalPrescribedFilledPair
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalTypedCarrierIntegral
import Papers.WP.Proof.Spectral.Huang.CutOrbitalIntegration.ActualPiece
import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierShapeLaw

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.CutOrbitalIntegration
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.CutOrbital
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- Actual intrinsic component identity for a represented child point. The
intermediate hPoint/hValue are outputs of exists_cut_component_orbitals.
The actual piece/core/source identification is the existing normal output of
the OWN true-cut family, with the whole isomorphism and every slot retained. -/
theorem component_value_is_actual_orbital_canonical
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
    (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenAmbientWPLift W0 g n X).group)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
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
    (p:PointWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W)
    (a:MulticurveCutData.Isomorphism (descriptorWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p) D)
    (c:Fin (descriptorWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p).components)
    (Y:G.Moduli (D.genus (a.vertexEquiv c)) (D.boundaryCount (a.vertexEquiv c))
      (D.boundaryLengths (lengthsWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p).val (a.vertexEquiv c)))
    (hID:reindexedIdentificationWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W W0 Slices st p a c Y)
    (hPos:∃i,i∉zeroSlots D (a.vertexEquiv c))
    (f:ℝ→ℝ) (T:ℝ) :
    F (a.vertexEquiv c) f T
      (moduliSlice (pieceReference W0 D st (a.vertexEquiv c))
        (cutLengthFace D (lengthsWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p) (a.vertexEquiv c))
        (((Slices.typeSource _ _ (st (a.vertexEquiv c))).toOriginal _
          (cutLengthFace D (lengthsWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p) (a.vertexEquiv c)).nonnegative).symm Y))=
      (∑gamma∈((pieceWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p c).model.curves.short T).filter
          (WP.External.ShortFullFillingGeometry.FullFilling (pieceWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p c).model
            (pieceWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p c).boundary),
        ∑nu∈Finset.Icc 1 ⌊T/(pieceWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p c).model.curves.length gamma⌋₊,
          (pieceWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p c).model.curves.length gamma*
            f (nu*(pieceWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p c).model.curves.length gamma)/
            Real.sinh (nu*(pieceWithLift A hcA (chosenAmbientWPLift W0 g n) beta D W p c).model.curves.length gamma/2)) :=
  component_value_is_actual_orbital A hcA W0 Slices M N D W beta st F hPoint hValue
    p a c Y hID hPos f T

end WP.V5.CutOrbitalIntegration

open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.SourceCuspLabels
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.CoreEndsDictionary WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

theorem exists_ambient_source_cusp_labels
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (g n:ℕ) (hg:WP.Stable g n) :
    ∃beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenAmbientWPLift W0 g n X).group,
      sourceLabelsAgreeWithLift A hcA (chosenAmbientWPLift W0 g n) beta W0 hg :=by
  let beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenAmbientWPLift W0 g n X).group:=fun X=>by
    let l:=chosenAmbientWPLift W0 g n X
    let :DiscreteTopology l.group:=source_lift_discrete (A.model g n X).surface l
    let :IsCancelSMul l.group ℍ:=source_lift_free (A.model g n X).surface l
    exact peripheralCuspEquiv (SB.group g n hg X) l
      ((W0.typeData g n hg).sourceCusps X).peripheral
  refine ⟨beta,?_⟩
  intro X j
  let l:=chosenAmbientWPLift W0 g n X
  let :DiscreteTopology l.group:=source_lift_discrete (A.model g n X).surface l
  let :IsCancelSMul l.group ℍ:=source_lift_free (A.model g n X).surface l
  let Gamma:=SB.group g n hg X
  let Q:=((W0.typeData g n hg).sourceCusps X).peripheral
  have hcls:(Quotient.mk (parabolicCuspSetoid l.group)
      (peripheralPrimitive Gamma l Q j):ParabolicCuspClass l.group)=
      Quotient.mk (parabolicCuspSetoid l.group) (cuspClassPrimitive l.group (beta X j)):=by
    change beta X j=Quotient.mk (parabolicCuspSetoid l.group)
      (cuspClassPrimitive l.group (beta X j))
    exact (Quotient.out_eq (beta X j)).symm
  have hbase:l.equivalence (peripheralPrimitive Gamma l Q j).val=Q.generator j:=
    l.equivalence.apply_symm_apply (Q.generator j)
  obtain ⟨b,hb|hb⟩:=(parabolicCuspClass_eq_iff l.group
    (peripheralPrimitive Gamma l Q j) (cuspClassPrimitive l.group (beta X j))).mp hcls
  · refine ⟨l.equivalence b,Or.inl ?_⟩
    have he:=congrArg l.equivalence hb
    have hh:=congrArg (fun z:Deck Gamma=>(z:PSL2)) he
    simpa only [map_mul,map_inv,hbase,Subgroup.coe_mul,Subgroup.coe_inv] using hh
  · refine ⟨l.equivalence b,Or.inr ?_⟩
    have he:=congrArg l.equivalence hb
    have hh:=congrArg (fun z:Deck Gamma=>(z:PSL2)) he
    simpa only [map_mul,map_inv,hbase,Subgroup.coe_mul,Subgroup.coe_inv] using hh

end WP.V5.SourceCuspLabels

namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.Representation WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.StarOrbitalCut WP.V5.StarOrbitalValues
open WP.V5.CutOrbitalIntegration WP.V5.OrbitalChildProduct WP.V5.OrbitalVolume
open WP.V5.WindowRecords WP.V5.RootFibre WP.V5.Local.CutSlot WP.V5.CutOrbital
open WP.Geometry.HyperbolicCusps WP.Critical.CutGraphData

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- On each geometrically realized ordered cut of descriptor D, sum the
original filling statistic on every actual root of the selected type. -/
def ambientTypedStarShape (h a k : ℕ)
    (f : ℝ → ℝ) (T : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  let B := A.model g n X
  let cB := hcA g n X
  let l := chosenAmbientWPLift W₀ g n X
  ∑' s : Window B r W,
    if Nonempty (MulticurveCutData.Isomorphism (descriptor B cB l (beta X) s) D)
    then
      ∑ c ∈ Finset.univ.filter (fun c =>
        (∀ e : Fin r, ∃ b : Fin 2, (descriptor B cB l (beta X) s).edgeVertex (e, b) = c) ∧
          carrierTypeMatch (descriptor B cB l (beta X) s) c h a k),
        ENNReal.ofReal (orbitalAtPiece (piece B cB l (beta X) s c) f T)
    else 0

include N in
/-- For each original finite physical shape and one type, the actual
unoriented root count and full volume product use the same WP chart
and exactly one physical edge Jacobian. -/
theorem actual_typed_shape_wp_lintegral_canonical (hg : WP.Stable g n)
    (hLabels : sourceLabelsAgreeWithLift A hcA (chosenAmbientWPLift W₀ g n) beta W₀ hg)
    (h20 : (g,n) ≠ (2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (h a k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ) (T B : ℝ)
    (hf : HuangTest f T B) (hf₀ : ∀ x, 0 ≤ f x) :
    Measurable (ambientTypedStarShape A hcA W₀ D W beta h a k f T) ∧
    (∫⁻ X, ambientTypedStarShape A hcA W₀ D W beta h a k f T X
      ∂G.wpMeasure g n (fun _ => 0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ W},
          (∑ c ∈ Finset.univ.filter (fun c =>
            (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b) = c) ∧ carrierTypeMatch D c h a k),
            ENNReal.ofReal (D.volumeProduct G x.val * rootAverage M D st c x f T)) *
              ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=
  actual_typed_shape_wp_lintegral A hcA W₀ Slices M N D W beta st hg hLabels h20
    hConnected hEuler h a k hk f T B hf hf₀

end WP.V5.Spectral.TypedCarrier

namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut WP.V5.RootRegularity
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFirstMean
open WP.V5.Stage1.TrueCutRecording WP.V5.OuterAssembly WP.V5.HuangLinearity
open WP.V5.Stage1.CarrierCount WP.V5.Spectral.OriginalCarrierKernel
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

/-- Original fixed-type signed observable, with the original WP source's
actual cusp labels. -/
def ambientWPFixedCarrierOrbital (hg : Stable g n) (h a k : ℕ)
    (f : ℝ → ℝ) (T : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  let beta := Classical.choose (WP.V5.SourceCuspLabels.exists_ambient_source_cusp_labels A hcA W₀ g n hg)
  originalTypedCarrierOrbital (A.model g n X) (hcA g n X)
    (chosenAmbientWPLift W₀ g n X) (beta X) h a k f T

include N Top in
/-- The literal signed source equation (J.15) on the genuine normalized WP
law on ambient signatures covered by the existing full-orbifold cutting law,
for each stable original carrier type with an exterior component. Its
root fibre and full weighted boundary volumes are those of the same source
surface, and the original physical slot factorial appears exactly once. -/
theorem original_wp_fixed_carrier_integral_J15_canonical (hst : Stable g n)
    (h₂₀ : (g,n) ≠ (2,0))
    (h a k : ℕ) (hs : Stable h (a + k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Integrable (ambientWPFixedCarrierOrbital A hcA W₀ hst h a k f T) (wpProbability G g n) ∧
    (∫ X, ambientWPFixedCarrierOrbital A hcA W₀ hst h a k f T X ∂wpProbability G g n) =
      huangCarrierIntegral G M g n h a k hs f T :=
  original_wp_fixed_carrier_integral_J15 A hcA W₀ Slices M N Top hst h₂₀ h a k hs hk f T B hf

end WP.V5.Spectral.TypedCarrier

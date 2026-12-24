import Papers.WP.Proof.Local.StarOrbitalCutLaw.Source
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Exact OWN single-root factorization of the SAME actual child-WP
product integral. No probabilistic normalization, integral identity or
new source-result field is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OrbitalChildProduct
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.CutOrbital WP.V5.StarOrbitalCut

/-- A genuine actual-family component is nonnegative under a nonnegative
test. These are OWN provider outputs, not new source fields. -/
theorem component_nonnegative_of_actual_values
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    {n r:ℕ} (D:MulticurveCutData n r) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hZero:∀c,¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0)
    (hPoint:∀c,(∃i,i∉zeroSlots D c) →
      ∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
        ∃(p:MarkedCarrierPoint W0)(C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage p.representation).val.group)
    (hValue:∀c,(∃i,i∉zeroSlots D c) →
      ∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
        (p:MarkedCarrierPoint W0)(C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage p.representation).val.group →
        F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)
    (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (c:Fin D.components)
    (q:PieceTotal W0 D st c) : 0≤F c f T q:=by
  by_cases hp:∃i,i∉zeroSlots D c
  · refine Quot.inductionOn q (fun tr=>?_) 
    obtain ⟨p,C,hC⟩:=hPoint c hp tr
    rw [hValue c hp f T tr p C hC]
    exact intrinsic_orbital_nonneg (p.surface Slices M) f T hf
  · rw [hZero c hp]

/-- Each root is integrated on its OWN same-G fibre, while every other
actual component contributes its full (unnormalized) WP mass ONCE. The full
allIncident candidate set remains. Empty/zero-mass fibres are included. -/
theorem full_star_product_lintegral
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (f:ℝ→ℝ) (T:ℝ) (hMeas:∀c,Measurable (F c f T))
    (hNonneg:∀c q,0≤F c f T q) (x:PositiveLengths r) :
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T ⟨x,Y⟩)
        ∂pieceWP (G:=G) D x.val)=
    ∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c),
      (∫⁻Z:G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c),
        ENNReal.ofReal (F c f T (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
          (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Z)))
          ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))*
      ∏d∈Finset.univ.erase c,
        G.wpMeasure (D.genus d) (D.boundaryCount d) (D.boundaryLengths x.val d) univ:=by
  let mu (c:Fin D.components):Measure
      (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=
    G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
  let (c:Fin D.components):IsFiniteMeasure (mu c):=⟨by
    exact lt_top_iff_ne_top.mpr
      (G.finite_volume _ _ _ (st c) (cutLengthFace D x c).nonnegative)⟩
  let value (c:Fin D.components)
      (Z:G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=
    F c f T (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
      (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Z))
  have hm (c:Fin D.components):Measurable (fun Z=>ENNReal.ofReal (value c Z)):=
    ((hMeas c).comp ((measurable_moduliSlice _ _).comp
      ((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm.measurable)).ennreal_ofReal
  have hs (Y:PieceTuple (G:=G) D x.val):
      ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T ⟨x,Y⟩)=
      ∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c),
        ENNReal.ofReal (value c (Y c)):=by
    unfold starCutOrbitalSum
    apply ENNReal.ofReal_sum_of_nonneg
    intro c _hc
    exact hNonneg c _
  change (∫⁻Y:PieceTuple (G:=G) D x.val,
      ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T ⟨x,Y⟩) ∂Measure.pi mu)=
    ∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c),
      (∫⁻Z,ENNReal.ofReal (value c Z) ∂mu c)*∏d∈Finset.univ.erase c,mu d univ
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hs),
    lintegral_finsetSum (μ:=Measure.pi mu)
      (Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c))
      (f:=fun (c:Fin D.components) (Y:PieceTuple (G:=G) D x.val)=>ENNReal.ofReal (value c (Y c)))
      (fun c _=>(hm c).comp (measurable_pi_apply c))]
  apply Finset.sum_congr rfl
  intro c _hc
  change (∫⁻Y:PieceTuple (G:=G) D x.val,ENNReal.ofReal (value c (Y c)) ∂Measure.pi mu)=_
  rw [←lintegral_map (hm c) (measurable_pi_apply c),Measure.pi_map_eval,lintegral_smul_measure]
  exact mul_comm _ _

end WP.V5.OrbitalChildProduct

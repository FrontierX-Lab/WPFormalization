import Papers.WP.Proof.Local.CuspLargeOrbitalCutLaw.Catalogue
import Papers.WP.Proof.Local.ActualOrbitalChildProduct.Product
import Papers.WP.Proof.Local.ActualOrbitalCatalogueWP.Source

/-! Exact OWN single-root factorization of the SAME actual child-WP
product integral. No probabilistic normalization, integral identity or
new source-result field is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.CuspAllocation
open WP.V5.OrbitalChildProduct
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.CutOrbital WP.V5.StarOrbitalCut

/-- The original actual nonsimple WP formula, now with each SINGLE root
fibre integrated separately and all complementary physical WP masses once.
The genuine original family still precedes ALL fixed-support tests. No
L1-finiteness, slot quotient or asymptotic mean is asserted merely from this
NN identity. -/
theorem exists_original_nonsimple_wp_child_product_cusp
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n) (hn:3≤n)
    (T:ℝ) (hT:0≤T) (hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ)) :
    ∃F:∀(r:ℕ)(o:Top.Orbit g n r)(c:Fin (Top.cut o).components),
      (ℝ→ℝ)→ℝ→PieceTotal W0 (Top.cut o) (Top.cut_stable o) c→ℝ,
      (∀(r:ℕ)(o:Top.Orbit g n r)(c:Fin (Top.cut o).components),
        (¬(∃i,i∉zeroSlots (Top.cut o) c) →∀f T q,F r o c f T q=0) ∧
        (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F r o c f T)) ∧
        ((∃i,i∉zeroSlots (Top.cut o) c) →
          (∀t:TotalRepresentation (pieceReference W0 (Top.cut o) (Top.cut_stable o) c) (zeroSlots (Top.cut o) c),
            ∃(p:MarkedCarrierPoint W0)(C:PSL2),
              t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
                (markedImage p.representation).val.group) ∧
          ∀(f:ℝ→ℝ)(T:ℝ)
            (t:TotalRepresentation (pieceReference W0 (Top.cut o) (Top.cut_stable o) c) (zeroSlots (Top.cut o) c))
            (p:MarkedCarrierPoint W0)(C:PSL2),
            t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
              (markedImage p.representation).val.group →
            F r o c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)) ∧
      ∀(f:ℝ→ℝ)(B:ℝ),HuangTest f T B →(∀x,0≤f x) →
        Measurable (fun X:G.Moduli g n (fun _=>0)=>
          ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)) ∧
        (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
          ∂G.wpMeasure g n (fun _=>0))=
        ∑r∈Finset.range (⌊2*T/Real.pi⌋₊+3),(r.factorial:ℝ≥0∞)⁻¹*
          ∑o:Top.Orbit g n r,((Top.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
            ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤2*T},
              (∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,(Top.cut o).edgeVertex (e,b)=c),
                (∫⁻Z:G.Moduli ((Top.cut o).genus c) ((Top.cut o).boundaryCount c)
                    ((Top.cut o).boundaryLengths x.val c),
                  ENNReal.ofReal (F r o c f T
                    (moduliSlice (pieceReference W0 (Top.cut o) (Top.cut_stable o) c)
                      (cutLengthFace (Top.cut o) x c)
                      (((Slices.typeSource _ _ (Top.cut_stable o c)).toOriginal _
                        (cutLengthFace (Top.cut o) x c).nonnegative).symm Z)))
                    ∂G.wpMeasure ((Top.cut o).genus c) ((Top.cut o).boundaryCount c)
                      ((Top.cut o).boundaryLengths x.val c))*
                ∏d∈Finset.univ.erase c,
                  G.wpMeasure ((Top.cut o).genus d) ((Top.cut o).boundaryCount d)
                    ((Top.cut o).boundaryLengths x.val d) univ)*
                  ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=by
  obtain ⟨F,hF,hLaw⟩:=WP.V5.CuspLargeOrbital.exists_original_nonsimple_cusp_wp_cut_formula
    A hcA W0 Slices M N Top hg hn T hT hComplex
  refine ⟨F,hF,?_⟩
  intro f B hf hNonneg
  have hpos (r:ℕ)(o:Top.Orbit g n r)(c:Fin (Top.cut o).components)
      (q:PieceTotal W0 (Top.cut o) (Top.cut_stable o) c):0≤F r o c f T q:=
    component_nonnegative_of_actual_values W0 Slices M (Top.cut o) (Top.cut_stable o) (F r o)
      (fun c=>(hF r o c).1) (fun c hp=>((hF r o c).2.2 hp).1)
      (fun c hp=>((hF r o c).2.2 hp).2) f T hNonneg c q
  have hprod (r:ℕ)(o:Top.Orbit g n r)(x:PositiveLengths r):=
    full_star_product_lintegral W0 Slices (Top.cut o) (Top.cut_stable o) (F r o) f T
      (fun c=>(hF r o c).2.1 f T B hf) (hpos r o) x
  refine ⟨(hLaw f B hf hNonneg).1,((hLaw f B hf hNonneg).2).trans ?_⟩
  apply Finset.sum_congr rfl
  intro r _hr
  congr 1
  apply Finset.sum_congr rfl
  intro o _ho
  congr 1
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall (fun x=>
    congrArg (fun z:ℝ≥0∞=>z*∏e,ENNReal.ofReal (x.val e)) (hprod r o x))

end WP.V5.CuspAllocation

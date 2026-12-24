import Papers.WP.Proof.Local.ActualOrbitalCatalogueWP.Partition
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! Actual physical AH roots classified by the finite NUMERICAL descriptor
catalogue only. No old orbitMem or geometry of arbitrary weak T is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OrbitalCatalogueWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RootedWindows
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.Representation
open WP.V5.StarOrbitalCut
open WP.V5.StarOrbitalValues WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- Original ambient nonsimple AH has a clean public TYPE and the actual
finite r!/full-I_D child-WP formula. The computed beta and K remain proof-local;
no statistical/result field, old orbitMem or geometric weak-T equality occurs.
ONE actual component family precedes ALL tests with this fixed support T. -/
theorem exists_original_nonsimple_wp_cut_formula
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (T:ℝ) (hT:0≤T) (hLarge:2*T/Real.pi+2<(g:ℝ)) :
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
              (∫⁻Y:PieceTuple (G:=G) (Top.cut o) x.val,
                ENNReal.ofReal (starCutOrbitalSum W0 Slices (Top.cut o) (Top.cut_stable o)
                  (F r o) f T ⟨x,Y⟩) ∂pieceWP (G:=G) (Top.cut o) x.val)*
                  ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=by
  obtain ⟨beta,hLabels⟩:=WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W0 g n hg
  have hg3:3≤g:=by
    by_contra hn
    have hgn:g≤2:=by omega
    have hgr:(g:ℝ)≤2:=by exact_mod_cast hgn
    have ht:0≤2*T/Real.pi:=div_nonneg (mul_nonneg (by norm_num) hT) Real.pi_pos.le
    linarith
  have h11:(g,n)≠(1,1):=by intro he;have hh:g=1:=congrArg Prod.fst he;omega
  have h20:(g,n)≠(2,0):=by intro he;have hh:g=2:=congrArg Prod.fst he;omega
  have hEach (r:ℕ)(o:Top.Orbit g n r):=
    exists_actual_star_shape_orbital_law A hcA W0 Slices M N (Top.cut o) (2*T) beta
      (Top.cut_stable o) hg hLabels h11 h20 (Top.cut_connected o) (Top.cut_euler o)
  choose F hF hLaw using hEach
  refine ⟨F,hF,?_⟩
  intro f B hf hNonneg
  have hm (r:ℕ)(o:Top.Orbit g n r):
      Measurable (actualStarShapeSum A hcA (Top.cut o) (2*T) beta f T):=
    (hLaw r o f T B hf hNonneg hT hLarge).1
  have hsum (r:ℕ):Measurable (fun X:G.Moduli g n (fun _=>0)=>
      ∑o:Top.Orbit g n r,actualStarShapeSum A hcA (Top.cut o) (2*T) beta f T X):=
    Finset.measurable_sum _ (fun o _=>hm r o)
  have hweighted (r:ℕ):Measurable (fun X:G.Moduli g n (fun _=>0)=>
      (r.factorial:ℝ≥0∞)⁻¹*∑o:Top.Orbit g n r,
        actualStarShapeSum A hcA (Top.cut o) (2*T) beta f T X):=
    measurable_const.mul (hsum r)
  have hEq:(fun X:G.Moduli g n (fun _=>0)=>
      ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T))=
      (fun X=>∑r∈Finset.range (⌊2*T/Real.pi⌋₊+3),(r.factorial:ℝ≥0∞)⁻¹*
        ∑o:Top.Orbit g n r,actualStarShapeSum A hcA (Top.cut o) (2*T) beta f T X):=
    funext (fun X=>original_nonsimple_eq_finite_catalogue_shapes A hcA W0 Top hg beta f T hNonneg X)
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact Finset.measurable_sum _ (fun r _=>hweighted r)
  · rw [hEq,lintegral_finsetSum _ (fun r _=>hweighted r)]
    apply Finset.sum_congr rfl
    intro r _hr
    rw [lintegral_const_mul _ (hsum r),lintegral_finsetSum _ (fun o _=>hm r o)]
    congr 1
    apply Finset.sum_congr rfl
    intro o _ho
    exact (hLaw r o f T B hf hNonneg hT hLarge).2.2

end WP.V5.OrbitalCatalogueWP

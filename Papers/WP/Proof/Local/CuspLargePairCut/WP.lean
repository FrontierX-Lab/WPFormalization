import Papers.WP.Proof.Local.CuspLargePairCut.Exterior
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Partition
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
namespace WP.V5.CuspPairCut
open WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RootedWindows
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.Representation
open WP.V5.AHPairCut WP.V5.AHCommonMinimum WP.V5.NSSecond WP.V5.Stage1.JointTopology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- Genuine ORIGINAL ambient second-product WP upper: actual finite
ordered windows, once-only numeric cut classes, full orientation index,
ONE physical Jacobian and same actual child AH family. All actual beta/K
choices remain in the proof. No moment/cover/disintegration result field.
The literal overlap term is retained for its independently proved O(g).
This finite formula precedes root-Pi/slot/S2 numerical normalization. -/
theorem exists_original_nonsimple_wp_pair_upper_cusp
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (T:ℝ) (hn3:3≤n) :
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
      ∀(f q:ℝ→ℝ)(B C:ℝ),HuangTest f T B →HuangTest q T C →
        (∀x,0≤f x) →(∀x,0≤q x) →
        (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T*
          nonsimpleOrbital (A.model g n X) q T) ∂G.wpMeasure g n (fun _=>0))≤
        (∑r∈Finset.range (2*(eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
          ∑o:Top.Orbit g n r,((Top.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
            ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤2*T},
              (∫⁻Y:PieceTuple (G:=G) (Top.cut o) x.val,
                ENNReal.ofReal (pairCutOrbitalSum W0 Slices (Top.cut o) (Top.cut_stable o)
                  (F r o) (eulerCap (4*T)) f q T T ⟨x,Y⟩)
                    ∂pieceWP (G:=G) (Top.cut o) x.val)*
                  ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)+
          ∫⁻X,ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|
            ∂G.wpMeasure g n (fun _=>0) :=by
  obtain ⟨beta,hLabels⟩:=WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W0 g n hg
  have h11:(g,n)≠(1,1):=by intro he;have hh:n=1:=congrArg Prod.snd he;omega
  have h20:(g,n)≠(2,0):=by intro he;have hh:n=0:=congrArg Prod.snd he;omega
  have hEach(r:ℕ)(o:Top.Orbit g n r):=
    exists_actual_pair_shape_orbital_law A hcA W0 Slices M N (Top.cut o) (2*T)
      (eulerCap (4*T)) beta (Top.cut_stable o) hg hLabels h11 h20
      (Top.cut_connected o) (Top.cut_euler o)
  choose F hF hLaw using hEach
  refine ⟨F,hF,?_⟩
  intro f q B C hf hq hfn hqn
  have hm(r:ℕ)(o:Top.Orbit g n r):
      Measurable (actualPairShapeSum A hcA (Top.cut o) (2*T) beta (eulerCap (4*T)) f q T T):=
    (hLaw r o f q T T B C hf hq).1
  have hsum(r:ℕ):Measurable (fun X:G.Moduli g n (fun _=>0)=>
      ∑o:Top.Orbit g n r,actualPairShapeSum A hcA (Top.cut o) (2*T) beta
        (eulerCap (4*T)) f q T T X):=Finset.measurable_sum _ (fun o _=>hm r o)
  let cutSum(X:G.Moduli g n (fun _=>0)):ℝ≥0∞:=
    ∑r∈Finset.range (2*(eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑o:Top.Orbit g n r,actualPairShapeSum A hcA (Top.cut o) (2*T) beta
        (eulerCap (4*T)) f q T T X
  have hweighted(r:ℕ):Measurable (fun X:G.Moduli g n (fun _=>0)=>
      (r.factorial:ℝ≥0∞)⁻¹*∑o:Top.Orbit g n r,
        actualPairShapeSum A hcA (Top.cut o) (2*T) beta (eulerCap (4*T)) f q T T X):=
    measurable_const.mul (hsum r)
  have hCutM:Measurable cutSum:=Finset.measurable_sum _ (fun r _=>hweighted r)
  have hPoint(X:G.Moduli g n (fun _=>0)):
      ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T*nonsimpleOrbital (A.model g n X) q T)≤
        cutSum X+ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|:=by
    have hp:=original_nonsimple_product_le_finite_windows_add_overlap
      (A.model g n X) (hcA g n X) (chosenSourceLift (A.model g n X).surface) (beta X)
      W0 (SB.regularity g n hg X) f q T hfn hqn
    simp_rw [actual_pair_window_sum_eq_shapes A hcA Top beta (2*T)
      (eulerCap (4*T)) f q T T hfn hqn X] at hp
    exact hp
  have hCutI:(∫⁻X,cutSum X ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (2*(eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
        ∑o:Top.Orbit g n r,((Top.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
          ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤2*T},
            (∫⁻Y:PieceTuple (G:=G) (Top.cut o) x.val,
              ENNReal.ofReal (pairCutOrbitalSum W0 Slices (Top.cut o) (Top.cut_stable o)
                (F r o) (eulerCap (4*T)) f q T T ⟨x,Y⟩)
                  ∂pieceWP (G:=G) (Top.cut o) x.val)*
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
    unfold cutSum
    rw [lintegral_finsetSum _ (fun r _=>hweighted r)]
    apply Finset.sum_congr rfl
    intro r _hr
    rw [lintegral_const_mul _ (hsum r),lintegral_finsetSum _ (fun o _=>hm r o)]
    congr 1
    apply Finset.sum_congr rfl
    intro o _ho
    exact (hLaw r o f q T T B C hf hq).2.2
  calc
    _≤∫⁻X,cutSum X+ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|
      ∂G.wpMeasure g n (fun _=>0):=lintegral_mono hPoint
    _=_:=by rw [lintegral_add_left hCutM,hCutI]

end WP.V5.CuspPairCut

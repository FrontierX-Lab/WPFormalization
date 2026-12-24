import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Volume
import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.ExactCatalogue
import Papers.WP.Proof.Local.DenseNonsimpleL1.MixedDisjoint

/-! The original nonsimple disjoint pair has an exact finite WP cut integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z u0 v0 w0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.RootedWindows
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.Representation
open WP.V5.AHPairCut WP.V5.AHCommonMinimum WP.V5.NSSecond WP.V5.Stage1.JointTopology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

open WP.V5.Stage1 WP.V5.OrbitalVolume

section Pointwise

open WP.V5.Local.SupportConjugation WP.V5.BoundedCodes
open WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.WindowRecords
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u0,v0} P}
  {H : HyperbolicCurveGeometry.{u0,v0,w0} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
  (h : DeckRegularity B.surface)

include W0 h in
/-- The original disjoint primitive moment equals the complete original finite window sum. -/
theorem original_disjoint_nonsimple_pairs_eq_finite_windows
    (f q:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x):
    ENNReal.ofReal (disjointTracePairSum B f q T) =
    ∑r∈Finset.range (2*(JointTopology.eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑'s:Window B r (2*T),windowPairOrbitalSum B hc l beta s
        (JointTopology.eulerCap (4*T)) f q T T:=by
  have hBound:=original_disjoint_nonsimple_pairs_eq_actual_catalogue B hc l beta W0 h f q T hf hq
  rw [actual_pair_target_sum_eq_catalogue B hc l beta f q T] at hBound
  rw [←actual_inverse_factorial_orbital_pair_orderings_finite B hc l beta
    (W:=2*T) (JointTopology.eulerCap (4*T)) f q T T] at hBound
  exact hBound

end Pointwise

/-- The actual positive disjoint integral over the finite cut catalogue. -/
def originalHuangDisjointCutVolume
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (M : HuangBorderedModuliFamily.{u,v,w} G)
    (Top : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ)
    (f q : ℝ → ℝ) (T : ℝ) : ℝ≥0∞ :=
    ∑r∈Finset.range (2*(JointTopology.eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑o:Top.Orbit g n r,((Top.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
        ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤2*T},
          (∑roots:Fin 2→Fin (Top.cut o).components,
            if PairCutCover.Eligible (Top.cut o) (JointTopology.eulerCap (4*T)) roots then
              ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
                rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
                rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0)*
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure

/-- Exact WP disintegration of both independently weighted original disjoint Huang observations. -/
theorem original_disjoint_nonsimple_wp_two_root_volume
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (T:ℝ) (hg3:3≤g) (f q:ℝ→ℝ) (B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q T C) (hfn:∀x,0≤f x) (hqn:∀x,0≤q x):
    (∫⁻X,ENNReal.ofReal (disjointTracePairSum (A.model g n X) f q T)
      ∂G.wpMeasure g n (fun _=>0)) =
    originalHuangDisjointCutVolume M Top g n f q T := by
  obtain ⟨beta,hLabels⟩:=WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W0 g n hg
  have h11:(g,n)≠(1,1):=by intro he;have hh:g=1:=congrArg Prod.fst he;omega
  have h20:(g,n)≠(2,0):=by intro he;have hh:g=2:=congrArg Prod.fst he;omega
  have hEach(r:ℕ)(o:Top.Orbit g n r):=
    exists_actual_pair_shape_orbital_law A hcA W0 Slices M N (Top.cut o) (2*T)
      (eulerCap (4*T)) beta (Top.cut_stable o) hg hLabels h11 h20
      (Top.cut_connected o) (Top.cut_euler o)
  choose F hF hLaw using hEach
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
  have hPoint (X : G.Moduli g n (fun _=>0)) :
      ENNReal.ofReal (disjointTracePairSum (A.model g n X) f q T) = cutSum X := by
    have he := original_disjoint_nonsimple_pairs_eq_finite_windows
      (A.model g n X) (hcA g n X) (chosenSourceLift (A.model g n X).surface) (beta X)
      W0 (SB.regularity g n hg X) f q T hfn hqn
    simp_rw [actual_pair_window_sum_eq_shapes A hcA Top beta (2*T)
      (eulerCap (4*T)) f q T T hfn hqn X] at he
    exact he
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
  have hInner(r:ℕ)(o:Top.Orbit g n r)(x:PositiveLengths r):
      (∫⁻Y:PieceTuple (G:=G) (Top.cut o) x.val,
        ENNReal.ofReal (AHPairCut.pairCutOrbitalSum W0 Slices (Top.cut o) (Top.cut_stable o)
          (F r o) (JointTopology.eulerCap (4*T)) f q T T ⟨x,Y⟩)
            ∂pieceWP (G:=G) (Top.cut o) x.val)=
      ∑roots:Fin 2→Fin (Top.cut o).components,
        if PairCutCover.Eligible (Top.cut o) (JointTopology.eulerCap (4*T)) roots then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0:=
    actual_pair_inner_volume_product W0 Slices M N (Top.cut o) (Top.cut_stable o)
      (F r o) (hF r o) (JointTopology.eulerCap (4*T)) x f q T T B C hf hq hfn hqn
  calc
    _ = ∫⁻X,cutSum X ∂G.wpMeasure g n (fun _=>0) := lintegral_congr hPoint
    _ = _ := by simpa only [hInner, originalHuangDisjointCutVolume] using hCutI

end WP.V5.AHPairWindows

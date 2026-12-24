import Papers.WP.Proof.Local.CuspLargePairCut.WP
import Papers.WP.Proof.Local.CuspLargePairCut.WP
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Masses

/-! Actual ORIGINAL ambient nonsimple second-product WP upper with literal
full physical volume product and TWO SAME-M all-repetition root averages.
All F/beta/K/e choices are proof-local. Root/slot/S2 combinatorial
normalization and the final statistical limit remain separate OWN steps. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.CuspPairCut
open WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral WP.V5.OrbitalPartition WP.V5.NSSecond
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1 WP.V5.OrbitalVolume

/-- Genuine actual two-root full-volume WP upper for the ORIGINAL unbased
NS product. Every positive repetition, ordered carrier, shared seam, loop
germ and original cusp label remains. No result interface, tuple-I rename,
volume positivity/division, pool cardinality or extra exchange two is used.
The literal overlap term is retained for its independently proved O(g). -/
theorem original_nonsimple_wp_two_root_volume_upper_cusp
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (T:ℝ) (hn3:3≤n) (f q:ℝ→ℝ) (B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q T C) (hfn:∀x,0≤f x) (hqn:∀x,0≤q x):
    (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T*
      nonsimpleOrbital (A.model g n X) q T) ∂G.wpMeasure g n (fun _=>0))≤
    (∑r∈Finset.range (2*(JointTopology.eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑o:Top.Orbit g n r,((Top.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
        ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤2*T},
          (∑roots:Fin 2→Fin (Top.cut o).components,
            if PairCutCover.Eligible (Top.cut o) (JointTopology.eulerCap (4*T)) roots then
              ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
                rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
                rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0)*
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)+
      ∫⁻X,ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|
        ∂G.wpMeasure g n (fun _=>0):=by
  obtain ⟨F,hF,hUpper⟩:=exists_original_nonsimple_wp_pair_upper_cusp
    A hcA W0 Slices M N Top hg T hn3
  have hu:=hUpper f q B C hf hq hfn hqn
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
  simp_rw [hInner] at hu
  exact hu

end WP.V5.CuspPairCut

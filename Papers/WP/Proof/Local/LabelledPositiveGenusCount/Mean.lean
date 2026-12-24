import Papers.WP.Proof.Local.LabelledPositiveGenusCount.Index

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace WP.V5.Local.LabelledPositiveCount
open WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Local.PositiveGenusWindow WP.V5.Local.ParabolicMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- Every valid fixed labelled incidence graph has a vanishing complete
rooted-count mean after division by the original physical area. -/
theorem graphBoxCount_normalized_mean_zero
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    {K M : ℕ} (i : GraphIndex K M) (hi : Valid i)
    (W : ℝ) (hW : 0≤W) (gs ns : ℕ→ℕ) (hs : ∀m,Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,graphBoxCount T i W X ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
  have hCover (e : Fin i.1.val) :
      (graphSkeleton i).edgeVertex (e,0)∈({graphRoot i}:Finset _) ∨
        (graphSkeleton i).edgeVertex (e,1)∈({graphRoot i}:Finset _) := by
    simpa only [Finset.mem_singleton] using hi.2.1 e
  have hRoot : ∀c∈({graphRoot i}:Finset _),Stable ((fun _=>graphGenus i) c)
      ((graphSkeleton i).degree c+(fun _=>graphCusps i) c) := by
    intro c hc
    simpa only [Finset.mem_singleton.mp hc] using hi.2.2.2
  have hp : 0<∑c∈({graphRoot i}:Finset _),(fun _=>graphGenus i) c := by
    simpa only [Finset.sum_singleton] using hi.2.2.1
  obtain ⟨_hFinite,hSmall⟩:=actual_positive_genus_area_normalized_expectation
    P G H T MI (graphSkeleton i) hi.1 {graphRoot i} (by simp) hCover
    (fun _=>graphGenus i) (fun _=>graphCusps i) hRoot hp W hW gs ns hs hg lam hlam hd
  apply ENNReal.tendsto_nhds_zero.mpr
  intro eps heps
  by_cases htop : eps=∞
  · subst eps
    exact Eventually.of_forall (fun _=>le_top)
  · have hr : 0<eps.toReal:=ENNReal.toReal_pos heps.ne' htop
    filter_upwards [hSmall eps.toReal hr] with m hm
    have he:=hm (fun _=>Icc (0:ℝ) W) (fun _=>measurableSet_Icc) (fun _=>Subset.rfl)
    simpa only [ENNReal.ofReal_toReal htop,graphBoxCount] using he

/-- ALL bounded labelled graphs, including loops, parallel edges and both
original germs, contribute a finite total whose normalized mean vanishes. -/
theorem allPositiveGraphCount_normalized_mean_zero
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (K M : ℕ) (W : ℝ) (hW : 0≤W) (gs ns : ℕ→ℕ) (hs : ∀m,Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,allPositiveGraphCount T K M W X ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
  have hi (i : GraphIndex K M) :
      Tendsto (fun m=>ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
        ∫⁻X,positiveGraphTerm T i W X ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
    by_cases hvalid : Valid i
    · simpa only [positiveGraphTerm,ite_eq_left hvalid] using
        graphBoxCount_normalized_mean_zero T MI i hvalid W hW gs ns hs hg lam hlam hd
    · simp only [positiveGraphTerm,ite_eq_right hvalid,lintegral_zero,mul_zero]
      exact tendsto_const_nhds
  have ht:=tendsto_finsetSum (Finset.univ : Finset (GraphIndex K M)) (fun i _=>hi i)
  simp only [Finset.sum_const_zero] at ht
  convert ht using 1
  funext m
  change ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      (∫⁻X,∑i : GraphIndex K M,positiveGraphTerm T i W X ∂wpProbability G (gs m) (ns m))=
    ∑i : GraphIndex K M,ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
      ∫⁻X,positiveGraphTerm T i W X ∂wpProbability G (gs m) (ns m)
  rw [lintegral_finsetSum _ (fun i _=>measurable_positiveGraphTerm T MI i W (gs m) (ns m)),
    Finset.mul_sum]

end WP.V5.Local.LabelledPositiveCount

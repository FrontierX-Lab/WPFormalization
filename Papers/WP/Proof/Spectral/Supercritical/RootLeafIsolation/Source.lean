import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Combinatorial
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanarRecognition.Source

/-! The genuine nested-pair event supplies the actual finite-cut root-leaf
conclusion. Every edge/primitive/cusp label remains the original T data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.RootLeafIsolation
open WP.External WP.RandomGeometry WP.Critical MeasureTheory Set Filter
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.NestedPlanarRecognition
open scoped Classical ENNReal Topology
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
    (C:CollarGeometry G H T){g n r:ℕ}

include C in
/-- For THIS actual short cut, the same low-score edge is an isolated root
leaf outside the proved event. Original side labels are derived from ho and
T.planarSide_iff; no label identity or no-nesting result is assumed. -/
theorem actual_short_cut_low_score_isolated (hg:17≤g)(X:G.Moduli g n (fun _=>0))
    (o:T.Orbit g n r)(kappa:Fin r→H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (root:Fin (T.cut o).components)(hpos:0<(T.cut o).genus root)
    (side:Fin r→Finset (Fin (T.cut o).components))
    (hside:∀e,(T.cut o).IsSide e (side e))(hgenus:∀e,(T.cut o).SideGenus (side e) 0)
    (R delta:ℝ)(hdelta:delta<2*Real.arsinh 1)(hQ:0<primitivePlanarEffectiveScale g n)
    (hshort:∀e,H.length (kappa e)≤delta)(hX:X∉nestedPathEvent T R delta)
    (e:Fin r)(hlow:Real.sqrt (primitivePlanarEffectiveScale g n)*H.length (kappa e)/
      ((((T.cut o).cuspSet (side e)).card:ℝ)-1)≤R):
    side e={PlanarCut.childEnd (T.cut o) side e} ∧
      PlanarCut.parentEnd (T.cut o) side e=root ∧(T.cut o).internalEdges (side e)=∅:=by
  have hcuts:∀f,∃U,(T.cut o).IsSide f U:=fun f=>⟨side f,hside f⟩
  have hroot:∀f,root∉side f:=fun f=>PlanarCut.root_not_mem_planar_side (T.cut o)
    (T.cut_connected o) hcuts root hpos f (side f) (hside f) (hgenus f)
  have hlabels (f:Fin r):H.planarSide (kappa f)=some ((T.cut o).cuspSet (side f)):=
    (T.planarSide_iff o X kappa ho (by omega) f _).mpr ⟨side f,hside f,hgenus f,rfl⟩
  apply isolated_root_leaf_of_no_nested_cusp_side (T.cut o) (T.cut_connected o) side hside hgenus
    (T.cut_stable o) root hroot e
  intro f _ hproper
  rcases hproper with hf|hf
  · exact hX (actual_nested_short_pair_mem_event T C hg X (kappa e) (kappa f)
      _ _ (hlabels e) (hlabels f) hf R delta hdelta (hshort e) (hshort f) hQ (Or.inr hlow))
  · exact hX (actual_nested_short_pair_mem_event T C hg X (kappa f) (kappa e)
      _ _ (hlabels f) (hlabels e) hf R delta hdelta (hshort f) (hshort e) hQ (Or.inl hlow))

include C in
/-- ONE measurable negligible WP event controls every actual planar short
cut and every low-score edge at once. All no-nesting premises are discharged
by the genuine source probability producer, with the same literal Q/periods. -/
theorem original_short_cut_isolation_measurable_envelope
    (MI:MirzakhaniIntegration G H T)(M:ℝ)(hM:0<M)(nseq:ℕ→ℕ)
    (hn:Tendsto (fun g:ℕ=>(nseq g:ℝ)/Real.sqrt g) atTop atTop)
    (hden:∀ᶠg in atTop,(nseq g:ℝ)≤M*(g:ℝ))
    (R delta:ℕ→ℝ)(hR:∀ᶠg in atTop,0≤R g)(hd:∀ᶠg in atTop,0≤delta g)
    (hdlim:Tendsto delta atTop (𝓝 0))(hprod:Tendsto (fun g=>R g*delta g) atTop (𝓝 0)):
    ∃E:(g:ℕ)→Set (G.Moduli g (nseq g) (fun _=>0)),
      (∀g,MeasurableSet (E g)) ∧ Tendsto (fun g=>wpProbability G g (nseq g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠg:ℕ in atTop,∀X:G.Moduli g (nseq g) (fun _=>0),X∉E g→
        ∀r:ℕ,∀o:T.Orbit g (nseq g) r,∀kappa:Fin r→H.Primitive g (nseq g) X,
        T.orbitMem o X kappa→∀root:Fin (T.cut o).components,0<(T.cut o).genus root→
        ∀side:Fin r→Finset (Fin (T.cut o).components),
        (∀e,(T.cut o).IsSide e (side e))→(∀e,(T.cut o).SideGenus (side e) 0)→
        (∀e,H.length (kappa e)≤delta g)→∀e:Fin r,
        Real.sqrt (primitivePlanarEffectiveScale g (nseq g))*H.length (kappa e)/
          ((((T.cut o).cuspSet (side e)).card:ℝ)-1)≤R g→
        side e={PlanarCut.childEnd (T.cut o) side e} ∧
          PlanarCut.parentEnd (T.cut o) side e=root ∧(T.cut o).internalEdges (side e)=∅:=by
  let E:(g:ℕ)→Set (G.Moduli g (nseq g) (fun _=>0)):=fun g=>nestedPathEvent T (R g) (delta g)
  obtain ⟨hm,hp⟩:=original_nested_path_probability_tendsto_zero T MI M hM nseq hn hden R delta hR hd hdlim hprod
  refine ⟨E,hm,hp,?_⟩
  have hQ:=primitive_planar_scale_tendsto_atTop nseq hn
  have hcol:0<2*Real.arsinh 1:=mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr (by norm_num))
  filter_upwards [eventually_ge_atTop (17:ℕ),hQ.eventually_gt_atTop 0,
    hdlim.eventually (gt_mem_nhds hcol)] with g hg hQg hsmall
  intro X hX r o kappa ho root hpos side hside hgenus hshort e hlow
  exact actual_short_cut_low_score_isolated T C hg X o kappa ho root hpos side hside hgenus
    (R g) (delta g) hsmall hQg hshort hX e hlow

end WP.V5.Stage1.RootLeafIsolation

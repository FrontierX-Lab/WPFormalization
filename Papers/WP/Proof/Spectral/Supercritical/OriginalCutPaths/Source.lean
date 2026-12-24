import Papers.WP.Proof.Spectral.Supercritical.OriginalCutPaths.Depth
import Papers.WP.Proof.Spectral.Supercritical.CutTreeContraction.TraceEnergy
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeOrientation

/-! The actual original-cut contraction consumes no path-data, descendant
weight identification, or nonretained-threshold result field. The remaining
analytic collar/endpoint-trace inequalities stay explicit, awaiting their
independent actual H1 supplier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.OriginalCutPaths
open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.CutTreeContraction Finset
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)

theorem original_cut_contracted_mean_energy
    (hc:D.ConnectedWithin univ)(side:Fin r→ Finset (Fin D.components))
    (hside:∀e,D.IsSide e (side e))(root:Fin D.components)(hroot:∀e,root∉side e)
    (m a:Fin D.components→ℝ)(hm:∀v,0≤ m v)(kappa p q:Fin r→ℝ)(hk:∀e,0≤ kappa e)
    (K tau T E:ℝ)(hK0:0≤ K)(htau:0< tau)(hcard:∀e,((side e).card:ℝ)≤ K)
    (hiso:∀e∈univ.filter (fun e:Fin r=>0<(∑v∈side e,m v) ∧kappa e/(∑v∈side e,m v)≤ tau),
      side e={childEnd D side e})
    (hcollar:∑e:Fin r,kappa e*(p e-q e)^2≤ E)
    (htrace:∑e:Fin r,(∑v∈side e,m v)*
      ((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2)≤ T*E):
    let retained:=univ.filter (fun e:Fin r=>0<(∑v∈side e,m v) ∧kappa e/(∑v∈side e,m v)≤ tau)
    let contracted:=univ\retained.image (childEnd D side)
    (∑v∈contracted,m v*(a v-a root)^2)≤(2*K/tau+4*K*T)*E:=by
  dsimp only
  let hcuts:∀e,∃U,D.IsSide e U:=fun e=>⟨side e,hside e⟩
  let paths:=rootPaths D hc hcuts root
  let retained:=univ.filter (fun e:Fin r=>0<(∑v∈side e,m v) ∧kappa e/(∑v∈side e,m v)≤ tau)
  let V:=univ\retained.image (childEnd D side)
  have hdesc (e:Fin r):descendantMass D m univ paths e=∑v∈side e,m v:=
    rootPaths_descendant_mass D hc hcuts root side hside hroot m e
  have hnr:∀e∈activeEdges D V paths,descendantMass D m univ paths e≤ kappa e/tau:=by
    intro e he
    obtain ⟨v,hv,hev⟩:=Finset.mem_biUnion.mp he
    have hvside:v∈side e:=(rootPaths_edge_mem_iff D hc hcuts root side hside hroot v e).mp hev
    have hnot:e∉retained:=by
      intro her
      have hvchild:v=childEnd D side e:=by simpa only [hiso e her,Finset.mem_singleton] using hvside
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨e,her,hvchild.symm⟩)
    rw[hdesc]
    by_cases hW:0<(∑v∈side e,m v)
    · have hrate:tau< kappa e/(∑v∈side e,m v):=lt_of_not_ge (fun hh=>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hW,hh⟩))
      apply (le_div_iff₀ htau).mpr
      have hh:=(lt_div_iff₀ hW).mp hrate
      nlinarith
    · exact (le_of_not_gt hW).trans (div_nonneg (hk e) htau.le)
  have htr:(∑e:Fin r,descendantMass D m univ paths e*
      ((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2))≤ T*E:=by
    simpa only [hdesc] using htrace
  exact actual_cut_contracted_mean_energy D root m a hm V paths K hK0
    (fun v _=>rootPaths_path D hc hcuts root v)
    (fun v _=>rootPaths_edges_nodup D hc hcuts root v)
    (fun v _=>rootPaths_length_bound D hc hcuts root side hside hroot K hK0 hcard v)
    kappa p q hk tau T E htau hnr hcollar htr

end WP.V5.Stage1.OriginalCutPaths

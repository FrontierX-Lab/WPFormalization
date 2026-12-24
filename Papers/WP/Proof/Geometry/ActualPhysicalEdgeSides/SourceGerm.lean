import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.Isolation
import Papers.WP.Proof.Geometry.CarrierMonodromy.Components
import Mathlib.Topology.Order.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric Topology
open scoped UpperHalfPlane
namespace WP.V5.Stage1.PhysicalSides
open WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

/-- The true complete-source lift of an original regular graph point has
exactly one whole geodesic as its local deleted set. The proof uses compact
original edge images and actual covering injectivity, so it needs no false
simple/disjoint assumption on the whole closed-curve catalogue. -/
theorem regular_edge_source_line_germ
    (S : QuotientSurface.{u}) (hc : S.domain=univ) (l : SL2Lift (sourceDeck S))
    (N : EmbeddedNetwork.{u,v} S.Point) (e : N.Edge)
    (a : PrimitiveAxis S.Γ S.domain) (hcurve : ∀ t,N.curve e t=S.project (a.axis t))
    (t : ℝ) (ht : t ∈ Ioo (N.start e) (N.finish e)) :
    ∃ r>0,ball (a.axis t) r ∩ (S.project ⁻¹' N.support)=
      ball (a.axis t) r ∩ range a.axis := by
  have hcov:=CarrierComponents.source_projection_covering S hc l
  obtain ⟨E,hxE,hE⟩:=hcov.isLocalHomeomorph (a.axis t)
  let V : Set ℝ:=Ioo (N.start e) (N.finish e) ∩ (a.axis ⁻¹' E.source)
  have hV:IsOpen V:=isOpen_Ioo.inter (E.open_source.preimage a.isometry.continuous)
  obtain ⟨c,d,hctd,hcd⟩:=mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds ⟨ht,hxE⟩)
  let aa:ℝ:=(c+t)/2
  let bb:ℝ:=(d+t)/2
  have hca:c<aa:=by dsimp[aa];linarith [hctd.1]
  have hat:aa<t:=by dsimp[aa];linarith [hctd.1]
  have htb:t<bb:=by dsimp[bb];linarith [hctd.2]
  have hbd:bb<d:=by dsimp[bb];linarith [hctd.2]
  have haa:aa∈V:=hcd ⟨hca,hat.trans hctd.2⟩
  have hbb:bb∈V:=hcd ⟨hctd.1.trans htb,hbd⟩
  have haxis:∀ u∈Ioo aa bb,a.axis u∈E.source:=by
    intro u hu
    exact (hcd ⟨hca.trans hu.1,hu.2.trans hbd⟩).2
  obtain ⟨rho,hrho,hgraph⟩:=edge_interior_local_graph N e t aa bb haa.1.1 hat htb hbb.1.2
  have hn:E.source ∩ S.project ⁻¹' ball (N.curve e t) rho ∈ 𝓝 (a.axis t):=
    (E.open_source.inter (isOpen_ball.preimage hcov.continuous)).mem_nhds
      ⟨hxE,by change S.project (a.axis t) ∈ ball (N.curve e t) rho;rw [←hcurve t];exact mem_ball_self hrho⟩
  obtain ⟨r0,hr0,hball⟩:=Metric.mem_nhds_iff.mp hn
  let r:=min r0 (min (t-N.start e) (N.finish e-t))
  have hr:0<r:=lt_min hr0 (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  have hrr0:r≤r0:=min_le_left _ _
  have hrs:r≤t-N.start e:=(min_le_right _ _).trans (min_le_left _ _)
  have hrf:r≤N.finish e-t:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    have hy0:=hball (ball_subset_ball hrr0 hy.1)
    obtain ⟨u,hu,huy⟩:=(hgraph.subset ⟨hy0.2,hy.2⟩).2
    have heq:a.axis u=y:=by
      apply E.injOn (haxis u hu) hy0.1
      rw [←hE,←hcurve u]
      exact huy
    exact ⟨hy.1,u,heq⟩
  · rintro y ⟨hyB,u,rfl⟩
    have habs:|u-t|<r:=by simpa only [Metric.mem_ball,a.isometry.dist_eq,Real.dist_eq] using hyB
    have hu:u∈Icc (N.start e) (N.finish e):=by
      obtain ⟨hlo,hhi⟩:=abs_lt.mp habs
      constructor <;> linarith
    refine ⟨hyB,?_⟩
    change S.project (a.axis u) ∈ N.support
    rw [←hcurve u]
    exact mem_iUnion.mpr ⟨e,u,hu,rfl⟩

end WP.V5.Stage1.PhysicalSides

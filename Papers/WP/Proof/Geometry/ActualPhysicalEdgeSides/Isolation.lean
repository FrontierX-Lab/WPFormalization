import Papers.WP.Proof.Critical.ShortConfigurationDartCounts
import Mathlib.Topology.MetricSpace.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric
namespace WP.V5.Stage1.PhysicalSides
open WP.Critical.ShortConfiguration

/-- An original open-edge point is never a graph vertex. -/
theorem edge_interior_not_vertex {X : Type u} [MetricSpace X]
    (N : EmbeddedNetwork.{u,v} X) (e : N.Edge) (t : ℝ)
    (ht : t ∈ Ioo (N.start e) (N.finish e)) : N.curve e t ∉ N.vertices := by
  exact fun h=>(Set.disjoint_left.mp (N.interior_avoids e) ⟨t,ht,rfl⟩ h)

/-- At a regular original edge point, any other CLOSED edge parameter
is the identical original edge and parameter. Endpoints/loops remain in
the graph and are excluded here by the true vertex condition. -/
theorem edge_interior_parameter_unique {X : Type u} [MetricSpace X]
    (N : EmbeddedNetwork.{u,v} X) (e : N.Edge) (t : ℝ)
    (ht : t ∈ Ioo (N.start e) (N.finish e)) (f : N.Edge) (a : ℝ)
    (ha : a ∈ Icc (N.start f) (N.finish f)) (heq : N.curve f a=N.curve e t) :
    f=e ∧ a=t := by
  have hn:=edge_interior_not_vertex N e t ht
  have hstart : N.start f<a := by
    apply lt_of_le_of_ne ha.1
    intro h
    apply hn
    rw [←heq,←h]
    exact N.start_vertex f
  have hfinish : a<N.finish f := by
    apply lt_of_le_of_ne ha.2
    intro h
    apply hn
    rw [←heq,h]
    exact N.finish_vertex f
  have hfe:f=e := by
    by_contra h
    exact Set.disjoint_left.mp (N.interiors_disjoint f e h)
      ⟨a,⟨hstart,hfinish⟩,heq⟩ ⟨t,ht,rfl⟩
  subst f
  exact ⟨rfl,N.interval_injective e ⟨hstart.le,hfinish⟩ ⟨ht.1.le,ht.2⟩ heq⟩

/-- A real ball around any original regular edge point sees exactly a
prescribed smaller original open subarc. This follows from actual compact
edge images and the original embedding, without a new chart hypothesis. -/
theorem edge_interior_local_graph {X : Type u} [MetricSpace X]
    (N : EmbeddedNetwork.{u,v} X) (e : N.Edge) (t a b : ℝ)
    (hsa : N.start e<a) (hat : a<t) (htb : t<b) (hbf : b<N.finish e) :
    ∃ r>0,ball (N.curve e t) r ∩ N.support=
      ball (N.curve e t) r ∩ (N.curve e '' Ioo a b) := by
  classical
  let K : Set X:=⋃ f : N.Edge,if f=e then
      (N.curve e '' Icc (N.start e) a) ∪ (N.curve e '' Icc b (N.finish e))
    else N.curve f '' Icc (N.start f) (N.finish f)
  have hK:IsCompact K:=isCompact_iUnion (fun f=>by
    split_ifs
    · exact ((isCompact_Icc.image (N.lipschitz e).continuous).union
        (isCompact_Icc.image (N.lipschitz e).continuous))
    · exact isCompact_Icc.image (N.lipschitz f).continuous)
  have ht:t∈Ioo (N.start e) (N.finish e):=⟨hsa.trans hat,htb.trans hbf⟩
  have hnot:N.curve e t∉K := by
    intro hp
    obtain ⟨f,hf⟩:=mem_iUnion.mp hp
    by_cases hfe:f=e
    · rw [ite_eq_left hfe] at hf
      rcases hf with ⟨c,hc,hce⟩ | ⟨c,hc,hce⟩
      · have hct: c=t:=(edge_interior_parameter_unique N e t ht e c ⟨hc.1,hc.2.trans (hat.le.trans (htb.le.trans hbf.le))⟩ hce).2
        exact (not_le_of_gt hat) (hct ▸ hc.2)
      · have hct: c=t:=(edge_interior_parameter_unique N e t ht e c ⟨(hsa.le.trans (hat.le.trans htb.le)).trans hc.1,hc.2⟩ hce).2
        exact (not_le_of_gt htb) (hct ▸ hc.1)
    · rw [ite_eq_right hfe] at hf
      obtain ⟨c,hc,hce⟩:=hf
      exact hfe (edge_interior_parameter_unique N e t ht f c hc hce).1
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨r,hr,Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyB,hyN⟩
    obtain ⟨f,c,hc,rfl⟩:=mem_iUnion.mp hyN
    have hf:f=e := by
      by_contra hfe
      apply hball hyB
      exact mem_iUnion.mpr ⟨f,by rw [ite_eq_right hfe];exact ⟨c,hc,rfl⟩⟩
    subst f
    have hca:a<c := by
      by_contra h
      apply hball hyB
      refine mem_iUnion.mpr ⟨e,?_⟩
      rw [ite_eq_left rfl]
      exact Or.inl ⟨c,⟨hc.1,le_of_not_gt h⟩,rfl⟩
    have hcb:c<b := by
      by_contra h
      apply hball hyB
      refine mem_iUnion.mpr ⟨e,?_⟩
      rw [ite_eq_left rfl]
      exact Or.inr ⟨c,⟨le_of_not_gt h,hc.2⟩,rfl⟩
    exact ⟨hyB,⟨c,⟨hca,hcb⟩,rfl⟩⟩
  · rintro y ⟨hyB,c,hc,rfl⟩
    exact ⟨hyB,mem_iUnion.mpr ⟨e,c,⟨hsa.le.trans hc.1.le,hc.2.le.trans hbf.le⟩,rfl⟩⟩

end WP.V5.Stage1.PhysicalSides

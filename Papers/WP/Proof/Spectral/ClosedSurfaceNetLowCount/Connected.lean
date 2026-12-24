import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Net
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
variable {M : Type*} [MetricSpace M]

theorem net_reachable_of_dist_lt (r : ℝ≥0) (a b : netSet (M:=M) r)
    (h : dist a.val b.val < 3*(r:ℝ)) : (netGraph r).Reachable a b := by
  by_cases he : a=b
  · exact he ▸ SimpleGraph.Reachable.refl a
  · exact SimpleGraph.Adj.reachable (show (netGraph r).Adj a b from ⟨he,h⟩)

/-- The actual distance graph of the actual net is connected. This uses
connectedness of the original whole metric space and the actual open balls,
not an assumed graph-connectivity supplier. -/
theorem netGraph_connected [CompactSpace M] [ConnectedSpace M]
    (r : ℝ≥0) (hr : 0<r) : (netGraph (M:=M) r).Connected := by
  classical
  obtain ⟨a, _⟩ := open_ball_cover r hr (Classical.choice (inferInstance : Nonempty M))
  have hforall : ∀ b, (netGraph r).Reachable a b := by
    intro b
    let U : Set M := ⋃ c : netSet (M:=M) r, ⋃ (_h : (netGraph r).Reachable a c),
      ball c.val (r:ℝ)
    let V : Set M := ⋃ c : netSet (M:=M) r, ⋃ (_h : ¬(netGraph r).Reachable a c),
      ball c.val (r:ℝ)
    have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hd : Disjoint U V := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      simp only [U,V,mem_iUnion] at hx hy
      obtain ⟨c,hc,hxc⟩ := hx
      obtain ⟨d,hd,hxd⟩ := hy
      apply hd
      have hrR : (0:ℝ)<r := hr
      have hcd : dist c.val d.val < 3*(r:ℝ) := by
        have hcR := mem_ball.mp hxc
        have hdR := mem_ball.mp hxd
        have htri := dist_triangle c.val x d.val
        rw [dist_comm c.val x] at htri
        linarith
      exact hc.trans (net_reachable_of_dist_lt r c d hcd)
    have hcover : U ∪ V = univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      obtain ⟨c,hc⟩ := open_ball_cover r hr x
      by_cases hreach : (netGraph r).Reachable a c
      · exact Or.inl (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hreach,hc⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hreach,hc⟩⟩)
    have heq : Uᶜ = V := by
      ext x
      constructor
      · intro hx
        have hh : x ∈ U ∪ V := by rw [hcover];exact mem_univ x
        exact hh.resolve_left hx
      · intro hx hxu
        exact Set.disjoint_left.mp hd hxu hx
    have hcomp : IsOpen Uᶜ := by rw [heq];exact hV
    have hcl : IsClopen U := ⟨by simpa only [compl_compl] using hcomp.isClosed_compl,hU⟩
    have ha : a.val ∈ U :=
      mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨SimpleGraph.Reachable.refl a,by simpa using hr⟩⟩
    have hUall := hcl.eq_univ ⟨a.val,ha⟩
    have hb : b.val ∈ U := by rw [hUall];exact mem_univ _
    simp only [U,mem_iUnion] at hb
    obtain ⟨c,hc,hbc⟩ := hb
    apply hc.trans
    apply net_reachable_of_dist_lt
    have hh := mem_ball.mp hbc
    have hrR : (0:ℝ)<r := hr
    rw [dist_comm] at hh
    linarith
  let : Nonempty (netSet (M:=M) r) := ⟨a⟩
  exact ⟨fun x y => (hforall x).symm.trans (hforall y)⟩

end WP.V5.Spectral.NetLowCount

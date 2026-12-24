import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamClosedReturns

/-! Interior points of a joined piece cannot come from the boundary or
interior of another piece. -/

set_option autoImplicit false
open Set

namespace WP.V5.Stage1.DisjointCarriers.GraphSeam

variable {V E G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : Algebra V E G}

theorem ambient_closed_to_interior_return (P : Geometry A X)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    {a b : V} {g : G} (hg : g ∈ generated A)
    {x : X} (hx : x ∈ closure (P.interior b)) (hy : g • x ∈ P.interior a) :
    a = b ∧ g ∈ A.group a ∧ x ∈ P.interior b := by
  obtain ⟨p,hp⟩ := exists_route_of_mem_generated A hConnect a b hg
  obtain ⟨w,hw,he⟩ := Word.exists_shortest p
  have hEval := he.trans hp
  have hyW : w.eval • x ∈ P.interior a := hEval.symm ▸ hy
  rw [← hEval]
  have hZone : w.eval • x ∈ closure (w.zone P) := by
    apply closure_mono _ (mem_closure_image (continuous_const_smul w.eval).continuousAt hx)
    rintro _ ⟨y,hy',rfl⟩
    exact Word.shortest_action_mem_zone P w hw hy'
  cases w with
  | here _ d =>
    have hBack := P.preserves _ d⁻¹ _ hyW
    exact ⟨rfl,d.property,by simpa only [Word.eval,Subgroup.coe_inv,inv_smul_smul] using hBack⟩
  | step e d tail =>
    let M : X ≃ₜ X := Homeomorph.smul d.val
    change (Word.step e d tail).eval • x ∈ closure (M '' P.exterior e) at hZone
    rw [← M.image_closure] at hZone
    obtain ⟨y,hy',hAt⟩ := hZone
    change d.val • y = (Word.step e d tail).eval • x at hAt
    have hBack := P.preserves (A.origin e) d⁻¹ _ (hAt.symm ▸ hyW)
    have hInside : y ∈ P.interior (A.origin e) := by
      simpa only [Subgroup.coe_inv,inv_smul_smul] using hBack
    exact (Set.disjoint_left.mp (P.disjoint_closed e) hInside hy').elim

end WP.V5.Stage1.DisjointCarriers.GraphSeam

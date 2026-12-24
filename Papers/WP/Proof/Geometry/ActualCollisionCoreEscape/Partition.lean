import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Connected.Basic

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Stage1.CollisionCoreEscape
open Set

/-- A connected locus covered by an actual locally finite disjoint closed
family lies in the ONE member it meets. No incidence/classification map is
assumed; the open separation is produced from the other closed members. -/
theorem preconnected_closed_partition {X:Type u} [TopologicalSpace X] {ι:Type v}
    (F:ι→Set X) (hF:∀i,IsClosed (F i)) (hLF:LocallyFinite F)
    (hp:Pairwise (fun i j=>Disjoint (F i) (F j)))
    (A:Set X) (hA:IsPreconnected A) (hcov:A⊆⋃i,F i)
    (i:ι) (hne:(A∩F i).Nonempty) : A⊆F i := by
  classical
  let D:Set X:=⋃j:{j:ι//j≠i},F j.val
  have hD:IsClosed D:=(hLF.comp_injective Subtype.val_injective).isClosed_iUnion (fun j=>hF j.val)
  have hFD:Disjoint (F i) D := by
    rw [Set.disjoint_left]
    intro x hx hxD
    obtain ⟨j,hj⟩:=mem_iUnion.mp hxD
    exact Set.disjoint_left.mp (hp j.property) hj hx
  have hUnion : (⋃j,F j)=F i∪D := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      by_cases he:j=i
      · exact Or.inl (he ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    · rintro (hx|hx)
      · exact mem_iUnion.mpr ⟨i,hx⟩
      · obtain ⟨j,hj⟩:=mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨j.val,hj⟩
  intro x hx
  by_contra hxi
  obtain ⟨y,hy,hyF⟩:=hne
  have hyD:y∉D:=fun hd=>Set.disjoint_left.mp hFD hyF hd
  have hcover : A⊆Dᶜ∪(F i)ᶜ := by
    intro z hz
    rcases (hUnion ▸ hcov hz) with hf|hd
    · exact Or.inl (fun hzd=>Set.disjoint_left.mp hFD hf hzd)
    · exact Or.inr (fun hzf=>Set.disjoint_left.mp hFD hzf hd)
  obtain ⟨z,hz,hzD,hzF⟩:=hA Dᶜ (F i)ᶜ hD.isOpen_compl (hF i).isOpen_compl hcover
    ⟨y,hy,hyD⟩ ⟨x,hx,hxi⟩
  rcases (hUnion ▸ hcov hz) with hf|hd
  · exact hzF hf
  · exact hzD hd

end WP.V5.Stage1.CollisionCoreEscape

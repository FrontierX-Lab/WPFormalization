import Papers.WP.Proof.Local.CutTree.Classical

/-! The full marked quotient may have funnels. A single embedded primitive
still gives at most two actual complementary components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane Classical

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree

/-- Every actual downstream component is represented by one of the two
neighbors of the original selected lift of the sole cuff. -/
theorem singleton_waist_downstairs_at_base_wall (Γ : SurfaceGroup) (a : PSLAxis Γ)
    (hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period)) :
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    ∃ c d : Vertex Γ cut, c ≠ d ∧
      range a.axis ⊆ frontier (componentRegion Γ cut c) ∧
      range a.axis ⊆ frontier (componentRegion Γ cut d) ∧
      ∀ z : DownstairsVertex Γ cut,
        z = downstairsComponent Γ cut c ∨ z = downstairsComponent Γ cut d := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  have hs : IsSimpleCut Γ cut := ⟨fun _ => hSimple,
    fun i j h => False.elim (h (Subsingleton.elim i j))⟩
  let L₀ : LiftedWall Γ cut := ⟨range a.axis,0,1,by simp only [cut,Subgroup.coe_one,one_smul,image_id']⟩
  obtain ⟨c,d,hne,_,_,hc,hd,hGerm⟩ := wall_two_chambers Γ cut hs L₀
  have hIncident (v : Vertex Γ cut)
      (h : L₀.val ⊆ frontier (componentRegion Γ cut v)) : v = c ∨ v = d := by
    have hx : a.axis 0 ∈ L₀.val := mem_range_self 0
    obtain ⟨U,hOpen,hxU,hCover⟩ := hGerm (a.axis 0) hx
    obtain ⟨z,hzU,hzV⟩ :=
      mem_closure_iff_nhds.mp (frontier_subset_closure (h hx)) U (hOpen.mem_nhds hxU)
    rcases hCover hzU with (hz | hz) | hz
    · exact False.elim (hzV.1 (by
        change projection Γ z ∈ downstairsCut Γ cut
        exact mem_iUnion.mpr ⟨0,z,hz,rfl⟩))
    · exact Or.inl (hzV.2.symm.trans hz.2)
    · exact Or.inr (hzV.2.symm.trans hz.2)
  let : Nontrivial (Vertex Γ cut) := ⟨⟨c,d,hne⟩⟩
  have hConn := (native_dualGraph_isTree Γ cut hs).connected.preconnected
  refine ⟨c,d,hne,hc,hd,?_⟩
  intro z
  obtain ⟨v,rfl⟩ := downstairsComponent_surjective Γ cut z
  obtain ⟨u,_,L,hL,_⟩ := hConn.exists_adj_of_nontrivial v
  obtain ⟨i,g,hLg⟩ := L.property
  let v' := componentAction Γ cut g⁻¹ v
  have hBack : (moveWall Γ cut g⁻¹ L).val = L₀.val := by
    change (fun x : ℍ => ((g⁻¹ : Deck Γ) : PSL2) • x) '' L.val = range a.axis
    rw [hLg,image_image]
    simp only [cut,Subgroup.coe_inv,inv_smul_smul,image_id']
  have hv' : L₀.val ⊆ frontier (componentRegion Γ cut v') := by
    rw [←hBack]
    exact moveWall_frontier Γ cut g⁻¹ L hL
  have hSame : downstairsComponent Γ cut v = downstairsComponent Γ cut v' :=
    (WP.V5.Local.CutTree.Classical.downstairs_component_orbit Γ cut hs v v').mpr ⟨g⁻¹,rfl⟩
  rw [hSame]
  rcases hIncident v' hv' with h | h
  · exact Or.inl (congrArg (downstairsComponent Γ cut) h)
  · exact Or.inr (congrArg (downstairsComponent Γ cut) h)

/-- There are at most two components of the actual one-curve complement.
Each is represented by an actual chamber touching the sole cuff. -/
theorem singleton_waist_downstairs_cases (Γ : SurfaceGroup) (a : PSLAxis Γ)
    (hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period)) :
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    ∃ c d : DownstairsVertex Γ cut, ∀ z, z = c ∨ z = d := by
  obtain ⟨c,d,_,_,_,h⟩ := singleton_waist_downstairs_at_base_wall Γ a hSimple
  exact ⟨_,_,h⟩

#print axioms singleton_waist_downstairs_at_base_wall
#print axioms singleton_waist_downstairs_cases

end WP.V5.Local.BorderedSource

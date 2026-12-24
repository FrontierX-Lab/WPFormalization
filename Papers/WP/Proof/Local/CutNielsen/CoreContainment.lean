import Papers.WP.Proof.Local.CutNielsen.ComponentArea
import Papers.WP.Proof.Local.CutTree.NativeDualTree

/-! Both automatic geometric containments for the actual closed chamber
and the axial hull of its literal stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.CosetUnfolding
open WP.V5.Local.BasedCarrier

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
  (c : Vertex Gamma cut)

theorem componentCore_subset_componentClosure (hs : IsSimpleCut Gamma cut) :
    coreDomain (componentSurface Gamma cut c).val.group ⊆ componentClosure Gamma cut c := by
  apply coreDomain_subset_invariant_convex _ _ isClosed_closure
    (Complement.Classical.cut_component_geometry Gamma cut hs c).1 (componentClosure_nonempty Gamma cut c)
  intro d x hx
  let K := componentStabilizer Gamma cut c
  let g := (subgroupDeckEquiv Gamma K).symm d
  have hv : ((g : Deck Gamma) : PSL2) = (d : PSL2) := by
    rw [← subgroupDeckEquiv_val Gamma K g,MulEquiv.apply_symm_apply]
  rw [← hv]
  exact componentClosure_invariant Gamma cut c g.val g.property x hx

private theorem whole_wall_at_component_frontier (hs : IsSimpleCut Gamma cut)
    {x : ℍ} (hx : x ∈ frontier (componentRegion Gamma cut c)) :
    ∃ L : LiftedWall Gamma cut, x ∈ L.val ∧ L.val ⊆ frontier (componentRegion Gamma cut c) := by
  have hCut := component_frontier_subset_ambient_cut Gamma cut c hx
  rw [preimage_downstairsCut_eq_liftedWalls] at hCut
  obtain ⟨L,hxL⟩ := mem_iUnion.mp hCut
  obtain ⟨a,b,_,_,_,ha,hb,hg⟩ := wall_two_chambers Gamma cut hs L
  obtain ⟨U,hU,hxU,hSub⟩ := hg x hxL
  obtain ⟨y,hy,hyC⟩ :=
    mem_closure_iff_nhds.mp (frontier_subset_closure hx) U (hU.mem_nhds hxU)
  refine ⟨L,hxL,?_⟩
  rcases hSub hy with (hyL | hyA) | hyB
  · exact False.elim (((mem_cutOpen_iff_wallValue Gamma cut y).mp hyC.1 L)
      ((wallValue_eq_zero_iff Gamma cut L y).mpr hyL))
  · exact hyA.2.symm.trans hyC.2 ▸ ha
  · exact hyB.2.symm.trans hyC.2 ▸ hb

theorem componentClosure_frontier_subset_core (hs : IsSimpleCut Gamma cut) :
    frontier (componentClosure Gamma cut c) ⊆ coreDomain (componentSurface Gamma cut c).val.group := by
  intro x hx
  have hx' : x ∈ frontier (componentRegion Gamma cut c) := by
    change x ∈ closure (closure (componentRegion Gamma cut c)) \ interior (closure (componentRegion Gamma cut c)) at hx
    rw [closure_closure,interior_closure_componentRegion] at hx
    change x ∈ closure (componentRegion Gamma cut c) \ interior (componentRegion Gamma cut c)
    rw [(componentRegion_isOpen Gamma cut c).interior_eq]
    exact hx
  obtain ⟨L,hxL,hLC⟩ := whole_wall_at_component_frontier Gamma cut c hs hx'
  obtain ⟨i,d,hL⟩ := L.property
  let g := d * (cut i).deck * d⁻¹
  have hgW : g ∈ wallStabilizer Gamma cut L :=
    primitive_lift_generator_mem_wallStabilizer Gamma cut L i d hL
  have hgC : g ∈ componentStabilizer Gamma cut c :=
    (mem_componentStabilizer_iff _ _ _ _).mpr (wallStabilizer_fixes_chamber Gamma cut hs L g hgW c hLC)
  have hG : (g : PSL2) ∈ (componentSurface Gamma cut c).val.group :=
    Subgroup.mem_map.mpr ⟨g,hgC,rfl⟩
  let f (t : ℝ) := (d : PSL2) • (cut i).axis t
  have hf : Isometry f := (isometry_smul ℍ (d : PSL2)).comp (cut i).isometry
  have hPeriod (t : ℝ) : (g : PSL2) • f t = f (t+(cut i).period) := by
    simp only [g,f,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,(cut i).translates]
  apply axisSet_subset_core _ _ hG ⟨f,hf,_,(cut i).period_pos,hPeriod⟩
  rw [axisSet_eq_range _ f hf _ (cut i).period_pos hPeriod]
  rw [hL,← Set.range_comp] at hxL
  exact hxL

end WP.V5.Local.CutNielsen

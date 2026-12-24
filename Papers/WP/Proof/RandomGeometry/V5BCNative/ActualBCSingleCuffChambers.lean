import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Local.TreeElliptic

/-! Read the adjacent chambers fixed by the exact primitive cuff.
Products of elliptic deck elements are handled in the actual cut tree. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups SimpleGraph

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BasedCarrier WP.V5.Local.ParabolicCut
open WP.V5.Local.BorderedSource

/-- In the actual cut tree, two deck elements which fix vertices and whose
product fixes a vertex have an actual common fixed chamber. -/
theorem bc_original_cut_common_fixed_of_product (Γ : SurfaceGroup) {r : ℕ}
    (a : Fin r → PSLAxis Γ) (hSimple : IsSimpleCut Γ a) (u v : Deck Γ)
    (hU : ∃ p, componentAction Γ a u p = p) (hV : ∃ p, componentAction Γ a v p = p)
    (hUV : ∃ p, componentAction Γ a (u * v) p = p) :
    ∃ p, componentAction Γ a u p = p ∧ componentAction Γ a v p = p := by
  obtain ⟨hTree,hAdj,_,_,_⟩ := WP.V5.Local.CutTree.Classical.dual_cut_tree Γ a hSimple
  let T := dualGraph Γ a
  let E (d : Deck Γ) : T ≃g T := ⟨componentAction Γ a d,fun {x y} => hAdj d x y⟩
  obtain ⟨x,hx⟩ := hU
  obtain ⟨y,hy⟩ := hV
  obtain ⟨z,hz⟩ := hUV
  have hZ : E u (E v z) = z := by
    change componentAction Γ a u (componentAction Γ a v z) = z
    rwa [←Equiv.Perm.mul_apply,←map_mul]
  exact TreeActions.fixed_sets_meet_of_product_fixes T hTree (E u) (E v) hx hy hZ

theorem bc_axial_powers_axisSet (g : PSL2) (a : ℝ → ℍ) (hA : Isometry a)
    (L : ℝ) (hL : 0 < L) (h : ∀ t, g • a t = a (t + L)) (n : ℤ) (hn : n ≠ 0) :
    axisSet (g ^ n) = range a := by
  have hs := psl_zpow_smul_axis g a L h n
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
    let b (t : ℝ) := a (-t)
    have hb : Isometry b := hA.comp (isometry_neg : Isometry fun t : ℝ => -t)
    have hP : 0 < -((n : ℝ)*L) := neg_pos.mpr (mul_neg_of_neg_of_pos hn' hL)
    have hbT (t : ℝ) : g ^ n • b t = b (t + -((n : ℝ)*L)) := by
      change g ^ n • a (-t) = a (-(t + -((n : ℝ)*L)))
      rw [hs]
      congr 1
      ring
    rw [axisSet_eq_range _ b hb _ hP hbT]
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨-t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨-t,by change a (-(-t)) = a t; rw [neg_neg]⟩
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact axisSet_eq_range _ a hA _ (mul_pos hn' hL) hs

private theorem bc_axial_fixes_only_own_wall (Γ : SurfaceGroup) (a : PSLAxis Γ)
    (L : LiftedWall Γ (fun _ : Fin 1 => a))
    (h : a.deck ∈ WP.V5.Local.CutTree.wallStabilizer Γ (fun _ : Fin 1 => a) L) :
    L.val = FN.axisWall a := by
  let cut := fun _ : Fin 1 => a
  obtain ⟨i,d,hL⟩ := L.property
  have hm := wallStabilizer_eq_primitive_zpowers Γ cut L i d hL
  rw [hm] at h
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h
  have hne : a.deck ≠ 1 := by
    intro he
    have hT := a.translates 0
    rw [he,Subgroup.coe_one,one_smul,zero_add] at hT
    exact a.period_pos.ne' (a.isometry.injective hT).symm
  have hn0 : n ≠ 0 := by
    intro hz
    rw [hz,zpow_zero] at hn
    exact hne hn.symm
  let b (t : ℝ) := (d : PSL2) • a.axis t
  let g : PSL2 := (d : PSL2) * (a.deck : PSL2) * (d : PSL2)⁻¹
  have hBT (t : ℝ) : g • b t = b (t + a.period) := by
    simp only [g,b,mul_smul,inv_smul_smul,a.translates]
  have hg : g ^ n = (a.deck : PSL2) := by
    have he := congrArg Subtype.val hn
    simpa only [cut,Subgroup.coe_zpow,Subgroup.coe_mul,Subgroup.coe_inv,g] using he
  have hB : axisSet (g ^ n) = range b :=
    bc_axial_powers_axisSet g b ((isometry_smul ℍ (d : PSL2)).comp a.isometry)
      a.period a.period_pos hBT n hn0
  rw [hg,axisSet_eq_range _ a.axis a.isometry a.period a.period_pos a.translates] at hB
  calc
    L.val = (fun z : ℍ => (d : PSL2) • z) '' range a.axis := hL
    _ = range b := (range_comp _ _).symm
    _ = FN.axisWall a := hB.symm

private theorem bc_walk_has_first_neighbor {V : Type} {T : SimpleGraph V} {x y : V}
    (w : T.Walk x y) (h : x ≠ y) : ∃ z, T.Adj x z := by
  cases w with
  | nil => exact (h rfl).elim
  | cons he _ => exact ⟨_,he⟩

/-- A fixed vertex of the primitive physical period is one of the two
actual adjacent chambers of its own lifted cuff. -/
theorem bc_original_cuff_fixed_vertex_is_adjacent (Γ : SurfaceGroup) (a : PSLAxis Γ)
    (D : CutSides a) (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (c : Vertex Γ (fun _ : Fin 1 => a))
    (hc : componentAction Γ (fun _ : Fin 1 => a) a.deck c = c) :
    c = actualSingleCutComponentEquiv Γ a D.left ∨
      c = actualSingleCutComponentEquiv Γ a D.right := by
  let cut := fun _ : Fin 1 => a
  let E := actualSingleCutComponentEquiv Γ a
  let x := E D.left
  let y := E D.right
  let T := dualGraph Γ cut
  have hs : IsSimpleCut Γ cut := by
    refine ⟨fun _ => hSimple,?_⟩
    exact fun i j h => (h (Subsingleton.elim i j)).elim
  obtain ⟨hTree,hAdj,_,_,_⟩ := WP.V5.Local.CutTree.Classical.dual_cut_tree Γ cut hs
  have hXY : T.Adj x y := (actual_single_cuff_tree_readout Γ a D hSimple).2.1
  let L₀ := originalLiftedWall Γ cut 0 1
  have hL₀ : L₀.val = FN.axisWall a := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range a.axis = _
    simp only [Subgroup.coe_one,one_smul,image_id',FN.axisWall]
  have hx : L₀.val ⊆ frontier (WP.V5.Local.CutTree.componentRegion Γ cut x) := by
    rw [hL₀,actualSingleCutComponentEquiv_region]
    exact D.leftFrontier
  have hy : L₀.val ⊆ frontier (WP.V5.Local.CutTree.componentRegion Γ cut y) := by
    rw [hL₀,actualSingleCutComponentEquiv_region]
    exact D.rightFrontier
  have hEdge : a.deck ∈ WP.V5.Local.CutTree.wallStabilizer Γ cut L₀ := by
    rw [wallStabilizer_eq_primitive_zpowers Γ cut L₀ 0 1 rfl]
    simp only [cut,one_mul,inv_one,mul_one]
    exact Subgroup.mem_zpowers a.deck
  have hFx : componentAction Γ cut a.deck x = x :=
    wallStabilizer_fixes_chamber Γ cut hs L₀ a.deck hEdge x hx
  let ρ : T ≃g T := ⟨componentAction Γ cut a.deck,fun {u v} => hAdj a.deck u v⟩
  have hp : (T.induce {z | ρ z = z}).Connected :=
    TreeActions.connected_fixed_vertices T hTree ρ ⟨x,hFx⟩
  by_cases hcx : c = x
  · exact Or.inl hcx
  let c' : {z | ρ z = z} := ⟨c,hc⟩
  let x' : {z | ρ z = z} := ⟨x,hFx⟩
  obtain ⟨w⟩ := hp.preconnected c' x'
  have hN : ∃ d, T.Adj c d ∧ componentAction Γ cut a.deck d = d := by
    obtain ⟨d,hd⟩ := bc_walk_has_first_neighbor w (fun he => hcx (congrArg Subtype.val he))
    exact ⟨d.val,hd,d.property⟩
  obtain ⟨d,⟨hcd,L,hcL,hdL⟩,hD⟩ := hN
  have hW : a.deck ∈ WP.V5.Local.CutTree.wallStabilizer Γ cut L := by
    rw [wallStabilizer_eq_edgeStabilizer Γ cut hs L hcd hcL hdL]
    exact ⟨hc,hD⟩
  have hSame : L = L₀ := Subtype.ext ((bc_axial_fixes_only_own_wall Γ a L hW).trans hL₀.symm)
  subst L
  right
  by_contra hcy
  have h₀ := positiveChamber_ne_of_common_wall Γ cut hs L₀ hcx hcL hx
  have h₁ := positiveChamber_ne_of_common_wall Γ cut hs L₀ hcy hcL hy
  have h₂ := positiveChamber_ne_of_common_wall Γ cut hs L₀ hXY.1 hx hy
  tauto

end WP.V5.Brownian.BC.FiniteForestGeometry

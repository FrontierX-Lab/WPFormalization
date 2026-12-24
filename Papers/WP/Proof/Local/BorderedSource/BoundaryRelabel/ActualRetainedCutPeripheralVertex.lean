import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedComponentEquiv
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutPrimitiveChamberIncidence

/-! Retained geodesic boundary words and cusp words determine the literal
fine chamber on their original coarse side. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel.FiniteCut

/-- An axial word whose literal geodesic lies in the relative cut complement
fixes the unique chamber containing its retained axis. -/
theorem axial_fixes_unique_relative_cut_component {Γ : SurfaceGroup} {r : ℕ}
    (b : Fin r → PSLAxis Γ) (p : PSLAxis Γ) (hAxis : range p.axis ⊆ cutOpen Γ b) :
    ∃! v : Vertex Γ b, componentAction Γ b p.deck v = v := by
  let z : ℍ := p.axis 0
  let hOpen : z ∈ cutOpen Γ b := hAxis (mem_range_self 0)
  let v : Vertex Γ b := ConnectedComponents.mk (⟨z,hOpen⟩ : CutPoint Γ b)
  have hz : z ∈ componentRegion Γ b v := ⟨hOpen,rfl⟩
  have hRegion : range p.axis ⊆ componentRegion Γ b v := by
    rw [componentRegion_eq_componentIn Γ b v ⟨z,hOpen⟩ rfl]
    exact (isPreconnected_range p.isometry.continuous).subset_connectedComponentIn
      (mem_range_self 0) hAxis
  have hp : (p.deck : PSL2) • z ∈ componentRegion Γ b v := by
    change (p.deck : PSL2) • p.axis 0 ∈ componentRegion Γ b v
    rw [p.translates]
    exact hRegion (mem_range_self _)
  refine ⟨v,(mem_componentStabilizer_iff Γ b v p.deck).mp
    (mem_componentStabilizer_of_point Γ b v p.deck z hz hp),?_⟩
  intro u hu
  let C := closure (componentRegion Γ b u)
  let K := (componentStabilizer Γ b u).map (Deck Γ).subtype
  have hInv (d : K) (x : ℍ) (hx : x ∈ C) : (d : PSL2) • x ∈ C := by
    obtain ⟨d',hd',hd⟩ := Subgroup.mem_map.mp d.property
    let F : ℍ ≃ₜ ℍ := Homeomorph.smul (α := ℍ) (d' : PSL2)
    have hF : F '' componentRegion Γ b u = componentRegion Γ b u :=
      (mem_componentStabilizer_iff_region Γ b u d').mp hd'
    have hC : F '' C = C := (F.image_closure _).trans (congrArg closure hF)
    rw [←hd,←hC]
    exact mem_image_of_mem F hx
  have hP : (p.deck : PSL2) ∈ K := ⟨p.deck,(mem_componentStabilizer_iff Γ b u p.deck).mpr hu,rfl⟩
  have hPax : IsAxial (p.deck : PSL2) := ⟨p.axis,p.isometry,p.period,p.period_pos,p.translates⟩
  have hIsConvex := geodesicallyConvex_of_klein_convex C (closure_component_klein_convex Γ b u)
  have hSubset := axisSet_subset_invariant_convex K C isClosed_closure hIsConvex
    ((componentRegion_nonempty Γ b u).mono subset_closure) hInv _ hP hPax
  rw [axisSet_eq_range _ p.axis p.isometry p.period p.period_pos p.translates] at hSubset
  obtain ⟨x,hxv,hxu⟩ := mem_closure_iff.mp (hSubset (mem_range_self (0 : ℝ)))
    (componentRegion Γ b v) (componentRegion_isOpen Γ b v) hz
  exact hxu.2.symm.trans hxv.2

/-- The retained wall word of a coarse boundary belongs to exactly one
relative fine chamber. The wall has no point on an inherited interior cut. -/
theorem retained_wall_fixes_unique_relative_fine_component {Γ : SurfaceGroup} {r q : ℕ}
    (A : Fin r → PSLAxis Γ) (c : Vertex Γ A)
    (b : Fin q → PSLAxis (componentSurface Γ A c))
    (hInside : ∀ i, range (b i).axis ⊆ componentRegion Γ A c)
    (p : PSLAxis (componentSurface Γ A c)) (hp : range p.axis ⊆ frontier (componentRegion Γ A c)) :
    ∃! v : Vertex (componentSurface Γ A c) b,
      componentAction (componentSurface Γ A c) b p.deck v = v :=
  axial_fixes_unique_relative_cut_component b p
    (hp.trans (original_coarse_frontier_mem_relative_cutOpen Γ A c b hInside))

/-- The physical wall of an inherited interior cuff remains incident to
its matching ambient fine chamber. The open coarse chamber contains the
whole wall, so the two frontier tests use the same points near it. -/
theorem original_nested_fine_wall_incident {Γ : SurfaceGroup} {r q k : ℕ}
    (A : Fin r → PSLAxis Γ) (c : Vertex Γ A)
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (u : Vertex (componentSurface Γ A c) b) (w : Vertex Γ B)
    (hRegion : componentRegion Γ B w =
      componentRegion Γ A c ∩ componentRegion (componentSurface Γ A c) b u)
    (L : LiftedWall (componentSurface Γ A c) b) (M : LiftedWall Γ B)
    (hL : L.val ⊆ frontier (componentRegion (componentSurface Γ A c) b u))
    (hInside : L.val ⊆ componentRegion Γ A c) (hWall : L.val = M.val) :
    M.val ⊆ frontier (componentRegion Γ B w) := by
  intro z hz
  have hzL : z ∈ L.val := hWall.symm ▸ hz
  have hzC : z ∈ componentRegion Γ A c := hInside hzL
  have hClosure : z ∈ closure (componentRegion Γ B w) := by
    rw [hRegion]
    apply mem_closure_iff.mpr
    intro U hU hzU
    obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp (frontier_subset_closure (hL hzL))
      (U ∩ componentRegion Γ A c) (hU.inter (componentRegion_isOpen Γ A c)) ⟨hzU,hzC⟩
    exact ⟨x,hx.1,hx.2,hx'⟩
  rw [frontier,(componentRegion_isOpen Γ B w).interior_eq]
  exact ⟨hClosure,fun h => ((mem_cutOpen_iff_wallValue Γ B z).mp h.1 M)
    ((wallValue_eq_zero_iff Γ B M z).mpr hz)⟩

/-- A retained physical boundary word fixes the matching ambient fine
chamber, so its same ambient primitive is the corresponding frontier wall. -/
theorem original_nested_retained_wall_incident {Γ : SurfaceGroup} {r q k : ℕ}
    (A : Fin r → PSLAxis Γ) (c : Vertex Γ A)
    (b : Fin q → PSLAxis (componentSurface Γ A c)) (B : Fin k → PSLAxis Γ)
    (u : Vertex (componentSurface Γ A c) b) (w : Vertex Γ B)
    (hDeck : Deck (componentSurface Γ B w) = Deck (componentSurface (componentSurface Γ A c) b u))
    (p : Deck (componentSurface Γ A c)) (hp : componentAction (componentSurface Γ A c) b p u = u)
    (i : Fin k) (d : Deck Γ)
    (hWord : (⟨p,subgroupPSL_le Γ (componentStabilizer Γ A c) p.property⟩ : Deck Γ) = d*(B i).deck*d⁻¹) :
    (orderedLiftedWall Γ B i d).val ⊆ frontier (componentRegion Γ B w) := by
  apply original_cut_wall_incident_of_primitive_mem_chamber Γ B i d w
  apply (mem_componentStabilizer_iff Γ B w _).mpr
  rw [←hWord]
  exact (original_nested_fine_deck_fixes_iff Γ A c b B u w hDeck p).mpr hp

end WP.V5.BoundaryRelabelProposal

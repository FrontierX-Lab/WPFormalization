import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeAdjacentWallSides
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalSide

/-! An actual fine chamber incident to a reference wall lies in one of
the two physical PSL side components used by the twist relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1.CoherentLift WP.V5.CutFillingNonsimple
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

private theorem frontier_pieceDomain_eq_frontier_component (F : Finset (Classes.Primitive l.group))
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    frontier (pieceDomain l.group F z) = frontier (cutComponent l.group F z) := by
  rw [(pieceDomain_closed l.group F z).frontier_eq,frontier,
    pieceDomain_interior_eq_component l.group F z hz,(cutComponent_open l.group F z).interior_eq]
  rfl

/-- The complete singleton-cuff chamber incident to the chosen original
wall is literally one of its two physical left and right side components. -/
theorem singleton_native_incident_chamber_is_physical_side_at_lift (a : PSLAxis Γ) (D : CutSides a)
    (c : Classes.Primitive l.group) (hc : Classes.trace l.group c = π '' range a.axis)
    (γ : l.group) (hWall : axisLift l.group c γ = axisWall a)
    (hSimple : InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
    (z : ℍ) (hz : z ∈ cutOpen l.group {c})
    (hL : axisLift l.group c γ ⊆ frontier (pieceDomain l.group {c} z)) :
    z ∈ componentRegion a D.left ∨ z ∈ componentRegion a D.right := by
  classical
  let F : Finset (Classes.Primitive l.group) := {c}
  have hS : ∀ c₀ ∈ F, InjOn (π ∘ (Classes.representative l.group c₀).axis)
      (Ico 0 (Classes.length l.group c₀)) := by
    intro c₀ hc₀
    have he : c₀ = c := Finset.mem_singleton.mp hc₀
    simpa only [he] using hSimple
  have hD : ∀ c₀ ∈ F, ∀ c₁ ∈ F, c₀ ≠ c₁ →
      Disjoint (Classes.trace l.group c₀) (Classes.trace l.group c₁) := by
    intro c₀ hc₀ c₁ hc₁ hne
    exact (hne ((Finset.mem_singleton.mp hc₀).trans (Finset.mem_singleton.mp hc₁).symm)).elim
  obtain ⟨p,hp⟩ := ConnectedComponents.surjective_coe D.left
  obtain ⟨q,hq⟩ := ConnectedComponents.surjective_coe D.right
  have hpL : p.val ∈ componentRegion a D.left := ⟨p,hp,rfl⟩
  have hqR : q.val ∈ componentRegion a D.right := ⟨q,hq,rfl⟩
  have hOpen := singleton_native_cut_open_eq_physical Γ l a c hc
  have hpO : p.val ∈ cutOpen l.group F := hOpen.symm ▸ p.property
  have hqO : q.val ∈ cutOpen l.group F := hOpen.symm ▸ q.property
  have hpC := singleton_native_chamber_eq_physical_side Γ l a c hc D.left p.val hpL
  have hqC := singleton_native_chamber_eq_physical_side Γ l a c hc D.right q.val hqR
  have hpFront : axisLift l.group c γ ⊆ frontier (pieceDomain l.group F p.val) := by
    rw [frontier_pieceDomain_eq_frontier_component Γ l F p.val hpO,hpC,hWall]
    exact D.leftFrontier
  have hqFront : axisLift l.group c γ ⊆ frontier (pieceDomain l.group F q.val) := by
    rw [frontier_pieceDomain_eq_frontier_component Γ l F q.val hqO,hqC,hWall]
    exact D.rightFrontier
  have hSides : cutLiftSide l.group p.val c γ ≠ cutLiftSide l.group q.val c γ := by
    intro he
    have hEq := native_components_eq_of_shared_wall_same_side l.group F hS hD p.val q.val hpO hqO
      c (Finset.mem_singleton_self c) γ hpFront hqFront he
    rw [hpC,hqC] at hEq
    obtain ⟨x,hx,hxp⟩ := D.leftSide hpL
    obtain ⟨y,hy,hyp⟩ := D.rightSide (hEq ▸ hpL)
    have he' := (isometry_smul ℍ D.normalization).injective (hxp.trans hyp.symm)
    subst y
    change x.re < 0 at hx
    change 0 < x.re at hy
    exact (not_lt_of_ge hy.le) hx
  have hChoice :
      cutLiftSide l.group z c γ = cutLiftSide l.group p.val c γ ∨
      cutLiftSide l.group z c γ = cutLiftSide l.group q.val c γ := by
    cases h₀ : cutLiftSide l.group p.val c γ <;>
      cases h₁ : cutLiftSide l.group q.val c γ <;>
      cases h₂ : cutLiftSide l.group z c γ <;> simp_all
  rcases hChoice with h | h
  · left
    have he := native_components_eq_of_shared_wall_same_side l.group F hS hD z p.val hz hpO
      c (Finset.mem_singleton_self c) γ hL hpFront h
    rw [← hpC,← he]
    exact mem_cutComponent l.group F z hz
  · right
    have he := native_components_eq_of_shared_wall_same_side l.group F hS hD z q.val hz hqO
      c (Finset.mem_singleton_self c) γ hL hqFront h
    rw [← hqC,← he]
    exact mem_cutComponent l.group F z hz

theorem singleton_native_incident_chamber_is_physical_side (a : PSLAxis Γ) (D : CutSides a)
    (c : Classes.Primitive l.group) (hc : Classes.trace l.group c = π '' range a.axis)
    (hWall : axisLift l.group c 1 = axisWall a)
    (hSimple : InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
    (z : ℍ) (hz : z ∈ cutOpen l.group {c})
    (hL : axisLift l.group c 1 ⊆ frontier (pieceDomain l.group {c} z)) :
    z ∈ componentRegion a D.left ∨ z ∈ componentRegion a D.right :=
  singleton_native_incident_chamber_is_physical_side_at_lift Γ l a D c hc 1 hWall hSimple z hz hL

/-- A word in a genuine fine chamber incident to the reference cuff
belongs to the actual PSL stabilizer of the incident physical side. -/
theorem fine_native_incident_stabilizer_in_physical_side_at_lift (a : PSLAxis Γ) (D : CutSides a)
    (F : Finset (Classes.Primitive l.group)) (c : Classes.Primitive l.group) (hcF : c ∈ F)
    (hc : Classes.trace l.group c = π '' range a.axis)
    (γ : l.group) (hWall : axisLift l.group c γ = axisWall a)
    (hSimple : InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
    (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (hL : axisLift l.group c γ ⊆ frontier (pieceDomain l.group F z))
    (g : l.group) (hg : g ∈ pieceStabilizer l.group F z) :
    (z ∈ componentRegion a D.left ∧ l.equivalence g ∈ componentStabilizer a D.left) ∨
    (z ∈ componentRegion a D.right ∧ l.equivalence g ∈ componentStabilizer a D.right) := by
  classical
  have hSub : ({c} : Finset (Classes.Primitive l.group)) ⊆ F := Finset.singleton_subset_iff.mpr hcF
  have hz₀ := cutOpen_antitone l.group hSub hz
  have hL' : axisLift l.group c γ ⊆ frontier (pieceDomain l.group {c} z) := by
    intro x hx
    have hxc : x ∈ pieceDomain l.group {c} z :=
      actual_domain_mono l.group hSub z ((pieceDomain_closed l.group F z).frontier_subset (hL hx))
    have hxcut : x ∈ upstairsCut l.group {c} := by
      refine ⟨c,Finset.mem_singleton_self c,?_⟩
      rw [← projection_axisLift l.group c γ]
      exact ⟨x,hx,rfl⟩
    rw [(pieceDomain_closed l.group {c} z).frontier_eq,pieceDomain_interior_eq_component l.group {c} z hz₀]
    exact ⟨hxc,fun h => (cutComponent_subset l.group {c} z h) hxcut⟩
  rcases singleton_native_incident_chamber_is_physical_side_at_lift Γ l a D c hc γ hWall hSimple z hz₀ hL' with h | h
  · exact Or.inl ⟨h,fine_native_stabilizer_mem_physical_side Γ l a F c hcF hc D.left z h hz g hg⟩
  · exact Or.inr ⟨h,fine_native_stabilizer_mem_physical_side Γ l a F c hcF hc D.right z h hz g hg⟩

theorem fine_native_incident_stabilizer_in_physical_side (a : PSLAxis Γ) (D : CutSides a)
    (F : Finset (Classes.Primitive l.group)) (c : Classes.Primitive l.group) (hcF : c ∈ F)
    (hc : Classes.trace l.group c = π '' range a.axis)
    (hWall : axisLift l.group c 1 = axisWall a)
    (hSimple : InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
    (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (hL : axisLift l.group c 1 ⊆ frontier (pieceDomain l.group F z))
    (g : l.group) (hg : g ∈ pieceStabilizer l.group F z) :
    (z ∈ componentRegion a D.left ∧ l.equivalence g ∈ componentStabilizer a D.left) ∨
    (z ∈ componentRegion a D.right ∧ l.equivalence g ∈ componentStabilizer a D.right) :=
  fine_native_incident_stabilizer_in_physical_side_at_lift Γ l a D F c hcF hc 1 hWall
    hSimple z hz hL g hg

#print axioms singleton_native_incident_chamber_is_physical_side_at_lift
#print axioms fine_native_incident_stabilizer_in_physical_side_at_lift
#print axioms singleton_native_incident_chamber_is_physical_side
#print axioms fine_native_incident_stabilizer_in_physical_side

end WP.V5.BoundaryRelabelProposal

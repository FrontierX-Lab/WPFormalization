import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDeck

/-! Compact radial sections of varying Dirichlet cells limit inside the given cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Filter

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
local notation "SL₂" => SL(2, ℝ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.BasedCarrier
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
local notation "D₀" => Deck R.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "G" r:max => BorderedWP.markedImage r
local notation "Δ" r:max => linearGroup (G r)
local notation "T" r:max => classicalLift (Deck (G r)) (And.right (Subtype.property (G r)))

variable {I : Type} (l : Ultrafilter I) {u : I → BorderedWP.MarkedRepresentation P 0}
    {ρ : BorderedWP.MarkedRepresentation P 0} (hu : Tendsto u (l : Filter I) (𝓝 ρ))
    (o : ℍ) (z : I → ℍ)
local notation "L" => (l : Filter I)

theorem in_cell {Γ : Subgroup SL₂} {x y t : ℍ} (ht : t ∈ dirichletCell Γ x)
    (he : dist x y + dist y t = dist x t) : y ∈ dirichletCell Γ x := by
  intro a
  have h := ht a
  have h' := dist_triangle t y (a • x)
  rw [dist_comm y x]
  rw [dist_comm t y] at h'
  rw [dist_comm t x] at h
  linarith

include hu in
theorem cell_limit {x : ℍ} (hx : Tendsto z L (𝓝 x))
    (hz : ∀ᶠ j in L, z j ∈ dirichletCell (Δ(u j)) o) :
    x ∈ dirichletCell (Δ ρ) o := by
  intro b
  obtain ⟨a,rfl⟩ := (lift ρ).surjective b
  have h₀ : Tendsto (fun j => (lift (u j) a : SL₂) • o) L (𝓝 ((lift ρ a : SL₂) • o)) := by
    simp_rw [lift_smul]
    have he : Continuous (fun s : Raw => s.val.hom a) :=
      (continuous_representation_evaluation R a).comp continuous_subtype_val
    exact ((he.tendsto ρ).comp hu).smul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (hx.dist tendsto_const_nhds) (hx.dist h₀)
    (hz.mono fun j hj => hj (lift (u j) a))

theorem compact_limit {X : Type} [TopologicalSpace X] {u : I → X} {K : Set X}
    (hk : IsCompact K) (hu : ∀ᶠ j in L, u j ∈ K) :
    ∃ x ∈ K, Tendsto u L (𝓝 x) := by
  obtain ⟨x,hx,h⟩ := hk.ultrafilter_le_nhds (l.map u) (by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hu)
  exact ⟨x,hx,by rwa [Ultrafilter.coe_map] at h⟩

include hu in
theorem radial_limit (hz : ∀ᶠ j in L, z j ∈ dirichletCell (Δ(u j)) o)
    (he : ¬ ∃ x, Tendsto z L (𝓝 x)) {d : ℝ} (hd : 0 < d) :
    ∃ (w : I → ℍ) (x : ℍ), Tendsto w L (𝓝 x) ∧
      x ∈ dirichletCell (Δ ρ) o ∧ x ∈ sphere o d ∧
      ∀ᶠ j in L, dist o (w j) + dist (w j) (z j) = dist o (z j) := by
  have ht : ∀ᶠ j in L, d ≤ dist o (z j) := by
    by_contra! hn
    have hm : ∀ᶠ j in L, z j ∈ closedBall o d :=
      hn.mono fun j hj =>
        mem_closedBall.mpr ((dist_comm _ _).trans_le hj.le)
    obtain ⟨x,_,hx⟩ := compact_limit l (isCompact_closedBall o d) hm
    exact he ⟨x,hx⟩
  choose! w hw using fun j (hj : d ≤ dist o (z j)) => before hd hj
  have hs : ∀ᶠ j in L, w j ∈ sphere o d :=
    ht.mono fun j hj => mem_sphere.mpr ((dist_comm _ _).trans (hw j hj).1)
  have ht' := ht.mono fun j hj => (hw j hj).2
  obtain ⟨x,hx,hx'⟩ := compact_limit l (isCompact_sphere o d) hs
  refine ⟨w,x,hx',cell_limit l hu o w hx' ?_,hx,ht'⟩
  exact (hz.and ht').mono fun _ h => in_cell h.1 h.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

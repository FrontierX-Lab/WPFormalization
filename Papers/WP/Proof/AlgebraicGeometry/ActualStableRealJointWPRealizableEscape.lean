import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableThin

/-! In a divergent marked cell a single primitive cusp word at each stage has vanishing
  displacement. -/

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

theorem same_depth (Γ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (x : ℍ) (a b : Γ) (ha : a ∈ primitiveParabolics Γ) (hb : b ∈ primitiveParabolics Γ)
    (ha' : dist x ((a : SL₂) • x) < 1 / 4)
    (hb' : dist x ((b : SL₂) • x) < 1 / 4) :
    dist x ((a : SL₂) • x) = dist x ((b : SL₂) • x) := by
  have hc := deck_commute_of_small_displacement Γ a b x (by linarith) (by linarith)
  rcases primitive_parabolic_eq_or_inv_of_commute Γ a b ha.1 ha.2.1 ha.2.2 hb.1 hb.2.2 hc
    with he | he
  · rw [he]
  · rw [he,Subgroup.coe_inv,← (isometry_smul ℍ (a : SL₂)).dist_eq x ((a : SL₂)⁻¹ • x),
      smul_inv_smul, dist_comm]

include hu in
theorem escape (hz : ∀ᶠ j in L, z j ∈ dirichletCell (Δ(u j)) o)
    (he : ¬ ∃ x, Tendsto z L (𝓝 x)) :
    ∃ c : ∀ j, Δ(u j), (∀ᶠ j in L, c j ∈ primitiveParabolics (Δ(u j))) ∧
      Tendsto (fun j => dist (z j) ((c j : SL₂) • z j)) L (𝓝 0) := by
  classical
  have h₀ := escape_thin l hu o z hz he (show (0:ℝ) < 1/4 by norm_num)
  let c (j : I) := Classical.epsilon fun b : Δ(u j) =>
    b ∈ primitiveParabolics (Δ(u j)) ∧ dist (z j) ((b : SL₂) • z j) < 1/4
  have hc : ∀ᶠ j in L, c j ∈ primitiveParabolics (Δ(u j)) ∧
      dist (z j) ((c j : SL₂) • z j) < 1/4 := h₀.mono fun _ hj => Classical.epsilon_spec hj
  refine ⟨c,hc.mono fun _ h => h.1,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hc,escape_thin l hu o z hz he (lt_min hε (by norm_num : (0:ℝ) < 1/4))]
    with j hj hj'
  obtain ⟨b,hb,hb'⟩ := hj'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,
    same_depth (Δ(u j)) _ _ _ hj.1 hb hj.2 (lt_min_iff.mp hb').2]
  exact (lt_min_iff.mp hb').1

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

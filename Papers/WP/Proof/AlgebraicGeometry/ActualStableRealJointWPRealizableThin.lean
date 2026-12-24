import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! An escaping sequence of representatives in marked cells becomes arbitrarily thin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Filter
open scoped ENNReal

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

include hu in
theorem disp_limit (a : D₀) {x : ℍ} (hx : Tendsto z L (𝓝 x)) :
    Tendsto (fun j => dist (z j) ((lift (u j) a : SL₂) • z j)) L
      (𝓝 (dist x ((lift ρ a : SL₂) • x))) := by
  simp_rw [lift_smul]
  have ha : Continuous (fun s : Raw => s.val.hom a) :=
    (continuous_representation_evaluation R a).comp continuous_subtype_val
  exact hx.dist (((ha.tendsto ρ).comp hu).smul hx)

include hu in
theorem escape_thin (hz : ∀ᶠ j in L, z j ∈ dirichletCell (Δ(u j)) o)
    (he : ¬ ∃ x, Tendsto z L (𝓝 x)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ j in L, ∃ c : Δ(u j), c ∈ primitiveParabolics (Δ(u j)) ∧
      dist (z j) ((c : SL₂) • z j) < b := by
  obtain ⟨d,hd,h₀⟩ := centre_radius ρ o
  let ε := min b d / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : 2*ε < d := by dsimp [ε]; linarith [min_le_right b d]
  obtain ⟨δ,hδ,hT⟩ := lower_depth hε
  let K := deepParabolicTruncation (Δ ρ) δ
  have hf : OrbitSurface.area (Δ ρ) univ ≠ ⊤ :=
    (actual_lift_total_area (G ρ) (T ρ)).trans_ne (completeMarking ρ).property.cofinite.2
  have hk := isCompact_dirichletLift (Δ ρ) o K
    (isCompact_deepParabolicTruncation (Δ ρ) hf δ hδ)
  obtain ⟨B,hB,hB'⟩ := hk.isBounded.subset_closedBall_lt 0 o
  obtain ⟨w,x,hw,hx,hs,het⟩ := radial_limit l hu o z hz he (show 0 < B+1 by linarith)
  have ht : OrbitSurface.projection (Δ ρ) x ∈ parabolicThinPart (Δ ρ) δ := by
    by_contra hn
    have := mem_closedBall.mp (hB' (show x ∈ dirichletLift (Δ ρ) o K from ⟨hx,hn⟩))
    linarith [mem_sphere.mp hs]
  obtain ⟨c,hc,hc'⟩ := exists_primitive_small_mover_at_lift (Δ ρ) δ x ht
  obtain ⟨a,rfl⟩ := (lift ρ).surjective c
  have h₁ := (disp_limit l hu w a hw).eventually (gt_mem_nhds
    (show dist x ((lift ρ a : SL₂) • x) < 2*δ from hc'))
  have h₂ := (disp_limit l hu (fun _ => o) a tendsto_const_nhds).eventually
    (lt_mem_nhds (hε'.trans_le (h₀ _ hc.1)))
  filter_upwards [hz,het,h₁,h₂] with j hj hj' hwj hoj
  have hcj := lift_cusp ρ (u j) a hc
  have hy := deep_segment hε hδ hT (Δ(u j)) _ hcj o (w j) (z j) hj hj'
    (not_lt.mpr (le_of_lt hoj)) hwj
  refine ⟨_,hcj,lt_of_lt_of_le hy ?_⟩
  dsimp [ε]
  linarith [min_le_left b d]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

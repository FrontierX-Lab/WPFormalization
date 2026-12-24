import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CompactCarrier
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Large actual metric balls have connected lift when the deck group is finitely generated. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreCover WP.V5.Stage1.CyclicFaces
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

private theorem hyperbolic_ball_joinedIn {x y : ℍ} {r : ℝ} (hy : y ∈ ball x r) :
    JoinedIn (ball x r) x y := by
  obtain ⟨γ,hγ,⟨a,ha⟩,⟨b,hb⟩,_⟩ := kleinSegment_isometric_line x y
  have hSegment := ((convex_uIcc a b).isPathConnected nonempty_uIcc).image hγ.continuous
  apply (hSegment.joinedIn x ⟨a,left_mem_uIcc,ha⟩ y ⟨b,right_mem_uIcc,hb⟩).mono
  rintro _ ⟨t,ht,rfl⟩
  have hle : dist (γ t) x ≤ dist y x := by
    rw [← ha,← hb,hγ.dist_eq,hγ.dist_eq,dist_comm t a,dist_comm b a]
    exact Real.dist_left_le_of_mem_uIcc ht
  exact mem_ball.mpr (hle.trans_lt hy)

/-- Every sufficiently large original metric ball contains the compact
full-deck carrier. Its real upstairs saturation stays path connected. -/
theorem original_large_orbit_ball_has_connected_lift
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    ∃ (z : ℍ) (R : ℝ), 0 < R ∧ ∀ r > R,
      IsCompact (closedBall (OrbitSurface.projection l.group z) r) ∧
      IsPathConnected (OrbitSurface.projection l.group ⁻¹'
        ball (OrbitSurface.projection l.group z) r) := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  obtain ⟨z,K,hK, hKCompact,_,_,hFull⟩ :=
    original_core_interior_compact_fullDeck_carrier Γ l hfg hnc
  obtain ⟨R,hR,hSub⟩ :=
    hKCompact.isBounded.subset_ball_lt 0 (OrbitSurface.projection l.group z)
  refine ⟨z,R,hR,fun r hr => ⟨isCompact_closedBall _ _, ?_⟩⟩
  let U := ball (OrbitSurface.projection l.group z) r
  have hKU : K ⊆ U := hSub.trans (ball_subset_ball hr.le)
  have hzU := hKU hK
  refine ⟨z,hzU,fun y hy => ?_⟩
  obtain ⟨g,hg⟩ := OrbitSurface.exists_dist_projection_eq l.group y z
  have hgPath : JoinedIn (OrbitSurface.projection l.group ⁻¹' U) z (g • z) := by
    apply JoinedIn.mono _ (preimage_mono hKU)
    apply (mem_subregionDeckGroup_iff_joinedIn l.group K z hK g).mp
    rw [hFull]
    exact Subgroup.mem_top _
  have hyBall : y ∈ ball (g • z) r := by
    change dist (OrbitSurface.projection l.group y) (OrbitSurface.projection l.group z) < r at hy
    exact mem_ball.mpr (hg ▸ hy)
  apply hgPath.trans ((hyperbolic_ball_joinedIn hyBall).mono ?_)
  intro x hx
  change dist (OrbitSurface.projection l.group x) (OrbitSurface.projection l.group z) < r
  rw [←OrbitSurface.projection_smul l.group g z]
  exact (OrbitSurface.dist_projection_le l.group x (g • z)).trans_lt hx

end WP.V5.Stage1.FGCore

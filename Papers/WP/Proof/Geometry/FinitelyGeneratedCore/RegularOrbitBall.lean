import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.OrbitBallCarrier
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletRegularRadii

/-! True local contacts of the compact carrier in the original orbit metric. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.CoherentLift

/-- Large radii can avoid every antipodal pair and every triple contact of
the orbit spheres for the same original coherent lift and basepoint. -/
private theorem exists_regular_orbit_ball_radius
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ] (z : ℍ) (R : ℝ) :
    ∃ r > R,
      (∀ a b : D, a ≠ b → dist (a • z) (b • z) ≠ 2 * r) ∧
      (∀ a b c : D, a ≠ b → a ≠ c → b ≠ c → ∀ x : ℍ,
        ¬ (dist x (a • z) = r ∧ dist x (b • z) = r ∧ dist x (c • z) = r)) := by
  let A := range (fun ab : D × D => dist (ab.1 • z) (ab.2 • z) / 2)
  let I := {abc : D × D × D // abc.1 ≠ abc.2.1 ∧ abc.1 ≠ abc.2.2 ∧ abc.2.1 ≠ abc.2.2}
  let C (i : I) : Set ℍ := {x | dist x (i.val.1 • z) = dist x (i.val.2.1 • z) ∧
    dist x (i.val.1 • z) = dist x (i.val.2.2 • z)}
  let B (i : I) := (fun x => dist x (i.val.1 • z)) '' C i
  have hSite : Function.Injective (fun a : D => a • z) :=
    fun a b h => IsCancelSMul.right_cancel a b z h
  have hB (i : I) : (B i).Countable :=
    (native_hyperbolic_circumcenter_unique _ _ _ (hSite.ne i.property.1)
      (hSite.ne i.property.2.1) (hSite.ne i.property.2.2)).countable.image _
  have hBad : (A ∪ ⋃ i : I, B i).Countable := (countable_range _).union (countable_iUnion hB)
  obtain ⟨r,hr,hGood⟩ := (hBad.dense_compl ℝ).inter_open_nonempty (Ioi R) isOpen_Ioi nonempty_Ioi
  refine ⟨r,hr,?_,?_⟩
  · intro a b _ hab
    exact hGood (Or.inl ⟨(a,b),by change dist (a • z) (b • z) / 2 = r; rw [hab]; ring⟩)
  · intro a b c hab hac hbc x hx
    let i : I := ⟨(a,b,c),hab,hac,hbc⟩
    exact hGood <| Or.inr <| mem_iUnion.mpr
      ⟨i,x,⟨hx.1.trans hx.2.1.symm,hx.1.trans hx.2.2.symm⟩,hx.1⟩

/-- Near a point at the cutoff radius of a closed quotient ball, exactly its real
contacting orbit disks describe the lift of the closed ball. -/
private theorem closed_orbitBall_level_contact_model
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] (z : ℍ) (r : ℝ) (hr : 0 < r)
    (x : ℍ) (hx : dist (OrbitSurface.projection D x) (OrbitSurface.projection D z) = r) :
    ∃ (F : Finset D) (V : Set ℍ), IsOpen V ∧ x ∈ V ∧ F.Nonempty ∧
      (∀ g : D, g ∈ F ↔ dist x (g • z) = r) ∧
      ∀ y ∈ V, OrbitSurface.projection D y ∈ closedBall (OrbitSurface.projection D z) r ↔
        ∃ g ∈ F, y ∈ closedBall (g • z) r := by
  classical
  have hNo (g : D) : r ≤ dist x (g • z) := by
    rw [←hx,←OrbitSurface.projection_smul D g z]
    exact OrbitSurface.dist_projection_le D x (g • z)
  let R := dist z x + r + 1
  let G := localMovers D z R
  have hNear {y : ℍ} (hy : y ∈ ball x 1) {g : D} (hg : dist y (g • z) ≤ r) : g ∈ G := by
    rw [show G = localMovers D z R from rfl,mem_localMovers]
    have h := dist_triangle4 z x y (g • z)
    have hy' : dist x y < 1 := dist_comm y x ▸ hy
    dsimp only [R]
    linarith [dist_nonneg (x := z) (y := x)]
  let F := G.filter (fun g : D => dist x (g • z) = r)
  let H := G.filter (fun g : D => dist x (g • z) ≠ r)
  have hF (g : D) : g ∈ F ↔ dist x (g • z) = r := by
    simp only [F,Finset.mem_filter,and_iff_right_iff_imp]
    intro hg
    exact hNear (mem_ball_self (by norm_num)) hg.le
  let V := ball x 1 ∩ ⋂ g ∈ H, {y : ℍ | r < dist y (g • z)}
  have hV : IsOpen V := isOpen_ball.inter <| isOpen_biInter_finset
    (fun g _ => isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hxV : x ∈ V := ⟨mem_ball_self (by norm_num),mem_iInter₂.mpr fun g hg =>
    lt_of_le_of_ne (hNo g) (Finset.mem_filter.mp hg).2.symm⟩
  have hEq (y : ℍ) (hy : y ∈ V) :
      OrbitSurface.projection D y ∈ closedBall (OrbitSurface.projection D z) r ↔
        ∃ g ∈ F, y ∈ closedBall (g • z) r := by
    constructor
    · intro hY
      obtain ⟨g,hg⟩ := OrbitSurface.exists_dist_projection_eq D y z
      have hgy : dist y (g • z) ≤ r := hg ▸ hY
      have hgG := hNear hy.1 hgy
      by_cases hE : dist x (g • z) = r
      · exact ⟨g,(hF g).mpr hE,hgy⟩
      · have hgH : g ∈ H := Finset.mem_filter.mpr ⟨hgG,hE⟩
        exact ((mem_iInter₂.mp hy.2 g hgH).not_ge hgy).elim
    · rintro ⟨g,_,hg⟩
      change dist (OrbitSurface.projection D y) (OrbitSurface.projection D z) ≤ r
      rw [←OrbitSurface.projection_smul D g z]
      exact (OrbitSurface.dist_projection_le D y (g • z)).trans hg
  obtain ⟨a,ha,_⟩ := (hEq x hxV).mp (mem_closedBall.mpr hx.le)
  exact ⟨F,V,hV,hxV,⟨a,ha⟩,hF,hEq⟩

/-- The original quotient admits a compact radius patch retaining the
full lifted connectedness, with one or two nontangent contacting disks
providing the whole local model at its actual frontier. -/
theorem original_regular_orbitBall_carrier
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    ∃ (z : ℍ) (r : ℝ), 0 < r ∧
      IsCompact (closedBall (OrbitSurface.projection l.group z) r) ∧
      IsPathConnected (OrbitSurface.projection l.group ⁻¹'
        ball (OrbitSurface.projection l.group z) r) ∧
      ∀ x : ℍ, dist (OrbitSurface.projection l.group x) (OrbitSurface.projection l.group z) = r →
        ∃ (F : Finset l.group) (V : Set ℍ), IsOpen V ∧ x ∈ V ∧ F.Nonempty ∧ F.card ≤ 2 ∧
          (∀ a ∈ F, dist x (a • z) = r) ∧
          (∀ a ∈ F, ∀ b ∈ F, a ≠ b → dist (a • z) (b • z) ≠ 2 * r) ∧
          ∀ y ∈ V, OrbitSurface.projection l.group y ∈
            closedBall (OrbitSurface.projection l.group z) r ↔
              ∃ g ∈ F, y ∈ closedBall (g • z) r := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  obtain ⟨z,R,hR,hLarge⟩ := original_large_orbit_ball_has_connected_lift Γ l hfg hnc
  obtain ⟨r,hRr,hPair,hTriple⟩ := exists_regular_orbit_ball_radius l.group z R
  obtain ⟨hK,hPC⟩ := hLarge r hRr
  have hr := hR.trans hRr
  refine ⟨z,r,hr,hK,hPC,fun x hx => ?_⟩
  obtain ⟨F,V,hV,hxV,hFN,hF,hEq⟩ :=
    closed_orbitBall_level_contact_model l.group z r hr x hx
  refine ⟨F,V,hV,hxV,hFN,?_,fun a ha => (hF a).mp ha,fun a _ b _ => hPair a b,hEq⟩
  by_contra! hLarge
  obtain ⟨S,hSF,hS⟩ := Finset.exists_subset_card_eq (show 3 ≤ F.card by omega)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hS
  exact hTriple a b c hab hac hbc x
    ⟨(hF a).mp (hSF (by simp)),(hF b).mp (hSF (by simp)),(hF c).mp (hSF (by simp))⟩

end WP.V5.Stage1.FGCore

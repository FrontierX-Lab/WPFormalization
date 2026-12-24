import Papers.WP.Proof.Geometry.HyperbolicDirichletCell

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel.OrbitSurface

namespace WP.Geometry.HyperbolicDirichlet

theorem exists_nearest_deck (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) :
    ∃ γ : Γ, ∀ δ : Γ, dist z (γ • o) ≤ dist z (δ • o) := by
  obtain ⟨γ, hγ⟩ := exists_orbitDistance_eq_dist Γ z o
  exact ⟨γ, fun δ => hγ ▸ orbitDistance_le_translate Γ z o δ⟩

/-- A genuine nearest point of the same original orbit, chosen from the
already proved attained orbit-distance minimum. -/
def nearestDeck (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) : Γ :=
  Classical.choose (exists_nearest_deck Γ o z)

theorem nearestDeck_min (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) (δ : Γ) :
    dist z (nearestDeck Γ o z • o) ≤ dist z (δ • o) :=
  Classical.choose_spec (exists_nearest_deck Γ o z) δ

def nearestOrbitPoint (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) : ℍ :=
  nearestDeck Γ o z • o

theorem nearestOrbitPoint_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) :
    nearestOrbitPoint Γ o z ∈ MulAction.orbit Γ o :=
  MulAction.mem_orbit _ _

theorem nearestOrbitPoint_min (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z q : ℍ)
    (hq : q ∈ MulAction.orbit Γ o) : dist z (nearestOrbitPoint Γ o z) ≤ dist z q := by
  obtain ⟨δ, rfl⟩ := MulAction.mem_orbit_iff.mp hq
  exact nearestDeck_min Γ o z δ

theorem dist_inv_smul_left (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (z w : ℍ) :
    dist (γ⁻¹ • z) w = dist z (γ • w) := by
  simpa only [smul_inv_smul] using ((isometry_action Γ γ).dist_eq (γ⁻¹ • z) w).symm

theorem mem_smul_dirichletCell_iff (Γ : Subgroup SL(2, ℝ)) (o z : ℍ) (γ : Γ) :
    z ∈ γ • dirichletCell Γ o ↔ ∀ δ : Γ, dist z (γ • o) ≤ dist z (δ • o) := by
  constructor
  · rintro ⟨y, hy, rfl⟩ δ
    have h := hy (γ⁻¹ * δ)
    convert h using 1
    · exact (isometry_action Γ γ).dist_eq y o
    · simpa only [mul_smul, smul_inv_smul] using
        (isometry_action Γ γ).dist_eq y ((γ⁻¹ * δ) • o)
  · intro h
    refine ⟨γ⁻¹ • z, ?_, smul_inv_smul γ z⟩
    intro δ
    rw [dist_inv_smul_left, dist_inv_smul_left, ← mul_smul]
    exact h (γ * δ)

theorem dirichletCell_smul (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) :
    dirichletCell Γ (γ • o) = γ • dirichletCell Γ o := by
  ext z
  rw [mem_smul_dirichletCell_iff]
  constructor
  · intro h δ
    simpa only [mul_smul, inv_smul_smul] using h (δ * γ⁻¹)
  · intro h δ
    simpa only [mul_smul] using h (δ * γ)

theorem nearest_inverse_mem_dirichletCell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) : (nearestDeck Γ o z)⁻¹ • z ∈ dirichletCell Γ o := by
  intro δ
  rw [dist_inv_smul_left, dist_inv_smul_left, ← mul_smul]
  exact nearestDeck_min Γ o z (nearestDeck Γ o z * δ)

theorem exists_mem_translate_dirichletCell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) : ∃ γ : Γ, z ∈ γ • dirichletCell Γ o :=
  ⟨nearestDeck Γ o z, (mem_smul_dirichletCell_iff Γ o z _).mpr (nearestDeck_min Γ o z)⟩

theorem iUnion_smul_dirichletCell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) :
    (⋃ γ : Γ, γ • dirichletCell Γ o) = univ := by
  ext z
  simp only [mem_iUnion, mem_univ, iff_true]
  exact exists_mem_translate_dirichletCell Γ o z

theorem projection_dirichletCell_surjective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (x : HyperbolicModel.OrbitSurface Γ) :
    ∃ z ∈ dirichletCell Γ o, HyperbolicModel.OrbitSurface.projection Γ z = x := by
  obtain ⟨z, hz⟩ := projection_surjective Γ x
  refine ⟨(nearestDeck Γ o z)⁻¹ • z, nearest_inverse_mem_dirichletCell Γ o z, ?_⟩
  exact (projection_smul Γ (nearestDeck Γ o z)⁻¹ z).trans hz

theorem center_mem_interior_dirichletCell (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) :
    o ∈ interior (dirichletCell Γ o) := by
  obtain ⟨r, hr, hsep⟩ := exists_ball_dist_lt_translate Γ o
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ball_mem_nhds o hr)
  intro z hz γ
  by_cases hγ : γ = 1
  · subst γ
    simpa only [one_smul] using (le_refl (dist z o))
  · exact (hsep z hz o (by simpa using hr) γ hγ).le

end WP.Geometry.HyperbolicDirichlet

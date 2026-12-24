import Papers.WP.Proof.Geometry.ActualDirichletLocalStar

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual nearest points of the original Γ orbit, as a finite subset of H2. -/
def nearestOrbitSites (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z : ℍ) : Finset ℍ := by
  classical
  exact (incidentTiles Γ o z).image (fun γ : Γ => γ • o)

theorem mem_nearestOrbitSites (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o z q : ℍ) :
    q ∈ nearestOrbitSites Γ o z ↔
      ∃ γ : Γ, γ • o = q ∧ ∀ δ : Γ, dist z q ≤ dist z (δ • o) := by
  classical
  simp only [nearestOrbitSites, Finset.mem_image, mem_incidentTiles]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, rfl, (mem_smul_dirichletCell_iff Γ o z γ).mp hγ⟩
  · rintro ⟨γ, rfl, hγ⟩
    exact ⟨γ, (mem_smul_dirichletCell_iff Γ o z γ).mpr hγ, rfl⟩

theorem nearestOrbitSites_card (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o z : ℍ) :
    (nearestOrbitSites Γ o z).card = (incidentTiles Γ o z).card := by
  classical
  exact Finset.card_image_of_injective _ (fun γ δ hh => IsCancelSMul.right_cancel γ δ o hh)

/-- At an original cell point, incidence is exactly equality with the base nearest distance. -/
theorem mem_incidentTiles_iff_distance_eq (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) (hz : z ∈ dirichletCell Γ o) (γ : Γ) :
    γ ∈ incidentTiles Γ o z ↔ dist z o = dist z (γ • o) := by
  rw [mem_incidentTiles]
  constructor
  · intro hh
    have hc := (mem_smul_dirichletCell_iff Γ o z γ).mp hh 1
    rw [one_smul] at hc
    exact le_antisymm (hz γ) hc
  · intro hh
    apply (mem_smul_dirichletCell_iff Γ o z γ).mpr
    intro δ
    rw [← hh]
    exact hz δ

/-- Original Γ multiplication transports actual incident indices bijectively. -/
theorem incidentTiles_inv_smul (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) (a : Γ) :
    incidentTiles Γ o (a⁻¹ • z) = (incidentTiles Γ o z).image (fun γ => a⁻¹ * γ) := by
  classical
  ext δ
  simp only [mem_incidentTiles, Finset.mem_image]
  constructor
  · intro hh
    refine ⟨a * δ, ?_, by simp⟩
    change z ∈ (a * δ) • dirichletCell Γ o
    rw [mul_smul, mem_smul_set_iff_inv_smul_mem]
    exact hh
  · rintro ⟨γ, hγ, rfl⟩
    change a⁻¹ • z ∈ (a⁻¹ * γ) • dirichletCell Γ o
    rw [mul_smul, mem_smul_set_iff_inv_smul_mem]
    simpa only [dirichletTile, inv_inv, smul_inv_smul] using hγ

theorem nearestOrbitSites_card_inv_smul (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o z : ℍ) (a : Γ) :
    (nearestOrbitSites Γ o (a⁻¹ • z)).card = (nearestOrbitSites Γ o z).card := by
  classical
  rw [nearestOrbitSites_card, nearestOrbitSites_card, incidentTiles_inv_smul]
  exact Finset.card_image_of_injective _ (fun γ δ hh => mul_left_cancel hh)

end WP.Geometry.HyperbolicDirichlet

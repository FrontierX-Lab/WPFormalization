import Papers.WP.Proof.Geometry.MetricDirichletContacts
import Papers.WP.Proof.Geometry.ActualGlobalKleinPolygon

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual metric contact at the original orbit site γ•o. -/
def dirichletContact (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) : Set ℍ :=
  {z ∈ dirichletCell Γ o | dist z o = dist z (γ • o)}

/-- The actual metric side is exactly the overlap of the original two cells. -/
theorem dirichletContact_eq_cell_inter_translate (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) :
    dirichletContact Γ o γ = dirichletCell Γ o ∩ γ • dirichletCell Γ o := by
  let : IsIsometricSMul Γ ℍ := ⟨OrbitSurface.isometry_action Γ⟩
  exact MetricDirichlet.contact_eq_cell_inter_translate o γ

/-- The same original inverse element pairs the entire actual metric contact. -/
theorem inv_smul_dirichletContact (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) :
    γ⁻¹ • dirichletContact Γ o γ = dirichletContact Γ o γ⁻¹ := by
  let : IsIsometricSMul Γ ℍ := ⟨OrbitSurface.isometry_action Γ⟩
  exact MetricDirichlet.inv_smul_contact o γ

theorem kleinDistanceForm_swap (o q : ℍ) (w : ℂ) :
    kleinDistanceForm q o w = -kleinDistanceForm o q w := by
  unfold kleinDistanceForm
  ring

/-- Exact compatibility with the actual original hyperbolic distance equality. -/
theorem dist_eq_iff_kleinDistanceForm_zero (o q z : ℍ) :
    dist z o = dist z q ↔ kleinDistanceForm o q (klein z) = 0 := by
  constructor
  · intro he
    have h1 := (dist_le_iff_klein_halfplane o q z).mp he.le
    have h2 := (dist_le_iff_klein_halfplane q o z).mp he.symm.le
    rw [kleinDistanceForm_swap] at h2
    linarith
  · intro hf
    apply le_antisymm
    · exact (dist_le_iff_klein_halfplane o q z).mpr hf.le
    · apply (dist_le_iff_klein_halfplane q o z).mpr
      rw [kleinDistanceForm_swap, hf, neg_zero]

/-- The true full-plane contact, including any ideal endpoints. -/
def closedDirichletContact (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) (γ : Γ) : Set ℂ :=
  {w ∈ fullKleinPolyhedron Γ o F | kleinDistanceForm o (γ • o) w = 0}

theorem klein_image_dirichletContact (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ) :
    klein '' dirichletContact Γ o γ = ball (0 : ℂ) 1 ∩ closedDirichletContact Γ o F γ := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hk : klein z ∈ ball (0 : ℂ) 1 ∩ fullKleinPolyhedron Γ o F := by
      rw [← klein_image_cell_full Γ o F hD]
      exact ⟨z, hz.1, rfl⟩
    exact ⟨hk.1, hk.2, (dist_eq_iff_kleinDistanceForm_zero o (γ • o) z).mp hz.2⟩
  · rintro ⟨hwB, hwP, hw0⟩
    have hk : w ∈ klein '' dirichletCell Γ o := by
      rw [klein_image_cell_full Γ o F hD]
      exact ⟨hwB, hwP⟩
    obtain ⟨z, hz, rfl⟩ := hk
    exact ⟨z, ⟨hz, (dist_eq_iff_kleinDistanceForm_zero o (γ • o) z).mpr hw0⟩, rfl⟩

theorem isClosed_closedDirichletContact (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) (γ : Γ) :
    IsClosed (closedDirichletContact Γ o F γ) := by
  apply (isClosed_fullKleinPolyhedron Γ o F).inter
  apply isClosed_eq ?_ continuous_const
  unfold kleinDistanceForm
  fun_prop

theorem convex_closedDirichletContact (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) (γ : Γ) :
    Convex ℝ (closedDirichletContact Γ o F γ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_fullKleinPolyhedron Γ o F hx.1 hy.1 ha hb hab, ?_⟩
  rw [kleinDistanceForm_combo o (γ • o) x y a b hab, hx.2, hy.2]
  simp

/-- A true nonempty metric side is dense in its whole Klein contact.  The nonempty metric
condition is proved later for every genuine cyclic edge; isolated ideal contacts are not used. -/
theorem closure_klein_dirichletContact (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ)
    (hn : (dirichletContact Γ o γ).Nonempty) :
    closure (klein '' dirichletContact Γ o γ) = closedDirichletContact Γ o F γ := by
  rw [klein_image_dirichletContact Γ o F hD]
  obtain ⟨z, hz⟩ := hn
  have hK : klein z ∈ ball (0 : ℂ) 1 ∩ closedDirichletContact Γ o F γ := by
    rw [← klein_image_dirichletContact Γ o F hD]
    exact ⟨z, hz, rfl⟩
  apply closure_convex_disk_cut _ (isClosed_closedDirichletContact Γ o F γ)
    (convex_closedDirichletContact Γ o F γ)
    (fun w hw => fullKleinPolyhedron_subset_disk Γ hf o F hD hw.1) (klein z) hK.2 hK.1

end WP.Geometry.HyperbolicDirichlet

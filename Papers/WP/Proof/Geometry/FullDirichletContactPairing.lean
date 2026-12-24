import Papers.WP.Proof.Geometry.ActualDirichletContacts
import Papers.WP.Proof.Geometry.KleinClosedDiskAction

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- Every genuine nondegenerate closed facet has an actual upper-half-plane metric point,
including when both endpoints are ideal. -/
theorem metric_contact_nonempty_of_closed_segment (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ) (a b : ℂ) (hab : a ≠ b)
    (he : closedDirichletContact Γ o F γ = segment ℝ a b) :
    (dirichletContact Γ o γ).Nonempty := by
  have ha : a ∈ closedBall (0 : ℂ) 1 := by
    have hh : a ∈ closedDirichletContact Γ o F γ := by rw [he]; exact left_mem_segment ℝ a b
    exact fullKleinPolyhedron_subset_disk Γ hf o F hD hh.1
  have hb : b ∈ closedBall (0 : ℂ) 1 := by
    have hh : b ∈ closedDirichletContact Γ o F γ := by rw [he]; exact right_mem_segment ℝ a b
    exact fullKleinPolyhedron_subset_disk Γ hf o F hD hh.1
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let m := midpoint ℝ a b
  have hmB : m ∈ ball (0 : ℂ) 1 := by
    have hh := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset ha hb hab
      (midpoint_mem_openSegment a b)
    simpa only [interior_closedBall'] using hh
  have hmC : m ∈ closedDirichletContact Γ o F γ := by rw [he]; exact midpoint_mem_segment a b
  have hm : m ∈ klein '' dirichletContact Γ o γ := by
    rw [klein_image_dirichletContact Γ o F hD]
    exact ⟨hmB, hmC⟩
  obtain ⟨z, hz, _⟩ := hm
  exact ⟨z, hz⟩

/-- The actual original inverse action agrees with the original rational Klein formula on
the whole metric contact, before taking any ideal closure. -/
theorem kleinAction_image_metric_contact (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (γ : Γ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))) ''
      (klein '' dirichletContact Γ o γ) = klein '' dirichletContact Γ o γ⁻¹ := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))
  calc
    kleinAction g '' (klein '' dirichletContact Γ o γ) =
        (fun z => kleinAction g (klein z)) '' dirichletContact Γ o γ := by rw [image_image]
    _ = klein '' (γ⁻¹ • dirichletContact Γ o γ) := by
      change _ = klein '' ((fun z : ℍ => γ⁻¹ • z) '' dirichletContact Γ o γ)
      rw [image_image]
      congr 1
      funext z
      exact kleinAction_klein g z
    _ = klein '' dirichletContact Γ o γ⁻¹ := by rw [inv_smul_dirichletContact]

/-- The full actual closed facet, with every ideal endpoint, is sent exactly to the full
opposite original contact.  No hypothesis that γ⁻¹ belongs to F is used. -/
theorem kleinAction_image_closed_contact (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ)
    (hn : (dirichletContact Γ o γ).Nonempty) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))) ''
      closedDirichletContact Γ o F γ = closedDirichletContact Γ o F γ⁻¹ := by
  have hnInv : (dirichletContact Γ o γ⁻¹).Nonempty := by
    obtain ⟨z, hz⟩ := hn
    refine ⟨γ⁻¹ • z, ?_⟩
    rw [← inv_smul_dirichletContact Γ o γ]
    exact ⟨z, hz, rfl⟩
  rw [← closure_klein_dirichletContact Γ hf o F hD γ hn]
  rw [kleinAction_image_closure]
  · rw [kleinAction_image_metric_contact, closure_klein_dirichletContact Γ hf o F hD γ⁻¹ hnInv]
  · rintro w ⟨z, hz, rfl⟩
    exact ball_subset_closedBall (by
      simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z)

/-- In particular this is a genuine bijection of the two full contacts, with inverse given
by the original group action on the whole closed disk. -/
theorem kleinAction_bijOn_closed_contact (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : Γ)
    (hn : (dirichletContact Γ o γ).Nonempty) :
    Set.BijOn (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))))
      (closedDirichletContact Γ o F γ) (closedDirichletContact Γ o F γ⁻¹) := by
  have he := kleinAction_image_closed_contact Γ hf o F hD γ hn
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [← he]
    exact ⟨z, hz, rfl⟩
  · intro x hx y hy hxy
    exact kleinAction_injOn_closedDisk _
      (fullKleinPolyhedron_subset_disk Γ hf o F hD hx.1)
      (fullKleinPolyhedron_subset_disk Γ hf o F hD hy.1) hxy
  · intro z hz
    rw [← he] at hz
    exact hz

end WP.Geometry.HyperbolicDirichlet

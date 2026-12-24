import Vendor.PlanarJordan.Schoenflies.JordanSchoenflies

noncomputable section
open Set Metric

namespace WP.Topology.ClosedSquareModel

/-- Coordinate identification, retaining the maximum metric on the CW parameter space. -/
def planeCoordinates : (Fin 2 → ℝ) ≃ₜ Schoenflies.Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph

@[simp] theorem planeCoordinates_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    planeCoordinates x i = x i := rfl

theorem supNorm_planeCoordinates (x : Fin 2 → ℝ) :
    Schoenflies.Plane.supNorm (planeCoordinates x) = ‖x‖ := by
  change max |x 0| |x 1| = ‖x‖
  apply le_antisymm
  · exact max_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 1)
  · apply (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg (x 0)) (le_max_left _ _))).mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _

@[simp] theorem planeCoordinates_mem_closedSquare (x : Fin 2 → ℝ) :
    planeCoordinates x ∈ Schoenflies.Plane.closedSquare 0 1 ↔ x ∈ closedBall 0 1 := by
  simp only [Schoenflies.Plane.closedSquare, Schoenflies.Plane.supDist, sub_zero,
    mem_ofPred_eq, supNorm_planeCoordinates, mem_closedBall, dist_zero_right]

@[simp] theorem planeCoordinates_mem_openSquare (x : Fin 2 → ℝ) :
    planeCoordinates x ∈ Schoenflies.Plane.openSquare 0 1 ↔ x ∈ ball 0 1 := by
  simp only [Schoenflies.Plane.openSquare, Schoenflies.Plane.supDist, sub_zero,
    mem_ofPred_eq, supNorm_planeCoordinates, mem_ball, dist_zero_right]

@[simp] theorem planeCoordinates_mem_modelCurve (x : Fin 2 → ℝ) :
    planeCoordinates x ∈ Schoenflies.modelCurve ↔ x ∈ sphere 0 1 := by
  change Schoenflies.Plane.supNorm (planeCoordinates x) = 1 ↔ dist x 0 = 1
  rw [supNorm_planeCoordinates, dist_zero_right]

theorem planeCoordinates_image_closedBall :
    planeCoordinates '' closedBall 0 1 = Schoenflies.Plane.closedSquare 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (planeCoordinates_mem_closedSquare x).mpr hx
  · intro hy
    refine ⟨planeCoordinates.symm y, ?_, planeCoordinates.apply_symm_apply y⟩
    exact (planeCoordinates_mem_closedSquare _).mp (by simpa using hy)

theorem planeCoordinates_image_ball :
    planeCoordinates '' ball 0 1 = Schoenflies.Plane.openSquare 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (planeCoordinates_mem_openSquare x).mpr hx
  · intro hy
    refine ⟨planeCoordinates.symm y, ?_, planeCoordinates.apply_symm_apply y⟩
    exact (planeCoordinates_mem_openSquare _).mp (by simpa using hy)

theorem planeCoordinates_image_sphere :
    planeCoordinates '' sphere 0 1 = Schoenflies.modelCurve := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (planeCoordinates_mem_modelCurve x).mpr hx
  · intro hy
    refine ⟨planeCoordinates.symm y, ?_, planeCoordinates.apply_symm_apply y⟩
    exact (planeCoordinates_mem_modelCurve _).mp (by simpa using hy)

/-- An actual Jordan closed fill has a genuine closed-square parameterization with
continuous inverse and exact interior/boundary images. No disk-fill property is assumed. -/
theorem exists_jordan_closed_square_parameterization (C : Set Schoenflies.Plane)
    (hC : Schoenflies.IsJordanCurve C) :
    ∃ (f : (Fin 2 → ℝ) → Schoenflies.Plane) (g : Schoenflies.Plane → (Fin 2 → ℝ)),
      ContinuousOn f (closedBall 0 1) ∧ ContinuousOn g (C ∪ Schoenflies.inside C) ∧
      MapsTo f (closedBall 0 1) (C ∪ Schoenflies.inside C) ∧
      MapsTo g (C ∪ Schoenflies.inside C) (closedBall 0 1) ∧
      InvOn g f (closedBall 0 1) (C ∪ Schoenflies.inside C) ∧
      f '' ball 0 1 = Schoenflies.inside C ∧ f '' sphere 0 1 = C := by
  obtain ⟨e⟩ := hC.homeomorph_modelCurve
  obtain ⟨u, v, hu, _⟩ := Schoenflies.exists_isHomeoOn_of_homeomorph e
  obtain ⟨F, G, hFG, hFu⟩ := Schoenflies.squareExtension C u v hC hu
  have hFC : F '' C = Schoenflies.modelCurve := hFu.image_eq.trans hu.image_eq
  have hGboundary : G '' Schoenflies.modelCurve = C :=
    hFG.image_inv_eq subset_union_left hFC
  have hFinside : F '' Schoenflies.inside C = Schoenflies.Plane.openSquare 0 1 := by
    rw [← Schoenflies.closedSquare_sdiff_modelCurve]
    exact Schoenflies.image_eq_diff_of_bijOn_union hFG.bijOn hFC
      (Schoenflies.disjoint_curve_inside C)
  have hGinside : G '' Schoenflies.Plane.openSquare 0 1 = Schoenflies.inside C :=
    hFG.image_inv_eq subset_union_right hFinside
  refine ⟨G ∘ planeCoordinates, planeCoordinates.symm ∘ F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hFG.continuousOn_inv.comp planeCoordinates.continuous.continuousOn
      (fun x hx => (planeCoordinates_mem_closedSquare x).mpr hx)
  · exact planeCoordinates.symm.continuous.comp_continuousOn hFG.continuousOn
  · intro x hx
    exact hFG.mapsTo_inv ((planeCoordinates_mem_closedSquare x).mpr hx)
  · intro x hx
    exact (planeCoordinates_mem_closedSquare _).mp (by
      simpa only [Function.comp_apply, planeCoordinates.apply_symm_apply] using hFG.mapsTo hx)
  · constructor
    · intro x hx
      change planeCoordinates.symm (F (G (planeCoordinates x))) = x
      rw [hFG.invOn.2 ((planeCoordinates_mem_closedSquare x).mpr hx),
        planeCoordinates.symm_apply_apply]
    · intro x hx
      change G (planeCoordinates (planeCoordinates.symm (F x))) = x
      rw [planeCoordinates.apply_symm_apply]
      exact hFG.invOn.1 hx
  · rw [image_comp, planeCoordinates_image_ball, hGinside]
  · rw [image_comp, planeCoordinates_image_sphere, hGboundary]

end WP.Topology.ClosedSquareModel

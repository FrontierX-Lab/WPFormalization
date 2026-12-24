import Papers.WP.Proof.Geometry.ActualEvenMetricDouble

/-! The actual wall involution respects the original even-group quotient,
with the literal orientation-reversing upstairs matrix. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)

/-- Reflection by an original chamber wall preserves equality in the true
even quotient, because the determinant-one subgroup is normal in the
original generated wall group. -/
theorem wall_reflect_preserves_even_projection_eq (i : BoundaryWall C) {x y : ℍ}
    (hxy : OrbitSurface.projection (wallEvenSL Γ C o ho) x =
      OrbitSurface.projection (wallEvenSL Γ C o ho) y) :
    OrbitSurface.projection (wallEvenSL Γ C o ho) (wallReflection C o ho i • x) =
      OrbitSurface.projection (wallEvenSL Γ C o ho) (wallReflection C o ho i • y) := by
  let E := wallEvenSL Γ C o ho
  let G := wallGeneratedGroup Γ C o ho
  let R := wallReflection C o ho i
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff E x y).mp hxy
  have hR : R ∈ G := Subgroup.subset_closure (Or.inl ⟨i,rfl⟩)
  let A := R * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)) * R⁻¹
  have hA : A ∈ G := G.mul_mem (G.mul_mem hR γ.property) (G.inv_mem hR)
  have hdet : A.det = 1 := by
    simp only [A,map_mul,map_inv,Matrix.SpecialLinearGroup.det_mapGL,mul_one,mul_inv_cancel]
  have hIm : A ∈ E.map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
    rw [wallEvenSL_image]
    exact ⟨hA,hdet⟩
  obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp hIm
  apply (OrbitSurface.projection_eq_iff E (R • x) (R • y)).mpr
  refine ⟨⟨a,ha⟩,?_⟩
  change (Matrix.SpecialLinearGroup.mapGL ℝ a) • (R • x) = R • y
  rw [he]
  simpa only [A,mul_smul,inv_smul_smul,Subgroup.smul_def,MulAction.compHom_smul_def] using
    congrArg (fun q : ℍ => R • q) hγ

end WP.Geometry.HyperbolicModel.ConvexDomain

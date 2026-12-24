import Papers.WP.Proof.Geometry.CuspOpeningLeafPieces
import Papers.WP.Proof.Geometry.DisjointParabolicCusps

/-! The height used by P.2 is on the literal old cusp. At period one,
the horocycle of length b has height 1/b; the same perpendicular
coordinate is used by the geometric opening and the old cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

theorem opening_matrix_zero_unipotent : openingMatrix 0 = unipotent 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [openingMatrix,unipotent]

/-- In the normalized old leaf frame, a cusp of circumference b starts at
height 1/b. This is an upstairs displacement statement and uses the actual
deck action, which is independent of the matrix lift sign. -/
theorem opening_old_cusp_displacement_iff_height
    (Γ : Subgroup SL(2,ℝ)) (γ : Γ)
    (hγ : ∀ z : ℍ, (γ : SL(2,ℝ)) • z = openingMatrix 0 • z)
    {b : ℝ} (hb : 0 < b) (z : ℍ) :
    dist z ((γ : SL(2,ℝ)) • z) < 2*Real.arsinh (b/2) ↔ 1/b < z.im := by
  let e := Real.arsinh (b/2)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (half_pos hb)
  have hden : 2*Real.sinh e = b := by dsimp [e]; rw [Real.sinh_arsinh]; ring
  rw [hγ,←signed_mem_horoball_iff (openingMatrix 0) 1 e
    (Or.inl opening_matrix_zero_unipotent) he z]
  change |(1:ℝ)|/(2*Real.sinh e) < z.im ↔ _
  rw [abs_one,hden]


theorem opening_old_cusp_region_eq_height
    (Γ : Subgroup SL(2,ℝ)) (hΓ : openingMatrix 0 ∈ Γ)
    {b : ℝ} (hb : 0 < b) :
    cuspRegion Γ (Real.arsinh (b/2)) ⟨openingMatrix 0,hΓ⟩ =
      OrbitSurface.projection Γ '' {z : ℍ | 1/b < z.im} :=
by
  unfold cuspRegion
  congr 1
  ext z
  exact opening_old_cusp_displacement_iff_height Γ ⟨openingMatrix 0,hΓ⟩ (fun _ => rfl) hb z

/-- The exact P.2 cutoff height lies inside the SAME old physical cusp
where the Appendix N cutoff is one. This supplies the full strip,
including both rails, independently of the arbitrary horizontal origin. -/
theorem original_opening_high_strip_plateau
    (Γ : Subgroup SL(2,ℝ)) (hΓ : openingMatrix 0 ∈ Γ)
    {b H : ℝ} (hb : 0 < b) (hH : 0 ≤ H)
    (φ : OrbitSurface Γ → ℝ)
    (hφ : EqOn φ 1 (cuspRegion Γ (Real.arsinh (b/2)) ⟨openingMatrix 0,hΓ⟩)) :
    ∀ y ≥ H+2+1/b, ∀ hy : 0 < y, ∀ x : ℝ,
      φ (OrbitSurface.projection Γ (openingRailPoint x y hy)) = 1 := by
  rw [opening_old_cusp_region_eq_height Γ hΓ hb] at hφ
  intro y hy hy₀ x
  apply hφ
  exact ⟨openingRailPoint x y hy₀,(show 1/b < y by linarith only [hy,hH]),rfl⟩

end WP.V5.CuspOpening

import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.ParabolicCoordinate
import Papers.WP.Proof.Geometry.ActualParabolicCusp

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The punctured-disk radius of the ORIGINAL displacement-e cusp. -/
def cuspDiskRadius (e : ℝ) : ℝ := Real.exp (-Real.pi / Real.sinh e)

theorem cuspDiskRadius_pos (e : ℝ) : 0 < cuspDiskRadius e := Real.exp_pos _

theorem cuspDiskRadius_lt_one (e : ℝ) (he : 0 < e) : cuspDiskRadius e < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (Real.sinh_pos_iff.mpr he)

theorem norm_upstairsCuspQ_lt_radius_iff (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (e : ℝ) (he : 0 < e) (z : ℍ) :
    ‖upstairsCuspQ P q z‖ < cuspDiskRadius e ↔
      |q| / (2 * Real.sinh e) < (P⁻¹ • z : ℍ).im := by
  have hq' : |q| ≠ 0 := abs_ne_zero.mpr hq
  have hs : Real.sinh e ≠ 0 := (Real.sinh_pos_iff.mpr he).ne'
  have hr : -2 * Real.pi * (|q| / (2 * Real.sinh e)) / |q| =
      -Real.pi / Real.sinh e := by field_simp
  simpa only [upstairsCuspQ, cuspDiskRadius, hr, UpperHalfPlane.coe_im] using
    (Function.Periodic.norm_qParam_lt_iff (abs_pos.mpr hq)
      (|q| / (2 * Real.sinh e)) (P⁻¹ • z : ℍ))

/-- EXACT membership, on the original orbit quotient and its existing cusp. -/
theorem cyclicCusp_iff_disk_radius (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (x : OrbitSurface (Subgroup.zpowers A)) :
    x ∈ cyclicCusp A e ↔
      ‖(parabolicDiskHomeomorph P A q hform hq x).val‖ < cuspDiskRadius e := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective _ x
  rw [projection_mem_cyclicCusp, parabolicDiskHomeomorph_projection,
    norm_upstairsCuspQ_lt_radius_iff P q hq e he z,
    displacementRegion_coordinate_height P A q hform hq e he]
  have hy : 0 < |q| / (2 * Real.sinh e) :=
    div_pos (abs_pos.mpr hq) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  exact Real.log_lt_log_iff hy (P⁻¹ • z : ℍ).im_pos

/-- Only the literal nested disk subtypes are flattened. -/
def nestedDiskHomeomorph (r : ℝ) (hr : r ≤ 1) :
    {w : PuncturedDisk 1 // ‖w.val‖ < r} ≃ₜ PuncturedDisk r where
  toFun w := ⟨w.val.val, w.val.property.1, w.property⟩
  invFun w := ⟨⟨w.val, w.property.1, w.property.2.trans_le hr⟩, w.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The EXISTING actual cyclic cusp is the precise punctured complex disk.
The e-cut radius is independent of the signed horizontal period. -/
def cyclicCuspDiskHomeomorph (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    cyclicCusp A e ≃ₜ PuncturedDisk (cuspDiskRadius e) :=
  ((parabolicDiskHomeomorph P A q hform hq).subtype
    (cyclicCusp_iff_disk_radius P A q hform hq e he)).trans
      (nestedDiskHomeomorph _ (cuspDiskRadius_lt_one e he).le)

@[simp] theorem cyclicCuspDiskHomeomorph_projection (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (z : ℍ) (hz : z ∈ displacementRegion A e) :
    (cyclicCuspDiskHomeomorph P A q hform hq e he
      ⟨OrbitSurface.projection (Subgroup.zpowers A) z,
        (projection_mem_cyclicCusp A e z).mpr hz⟩).val = upstairsCuspQ P q z := rfl

/-- The actual disk parameterization INTO the same original surface, through
its existing cyclic cusp inclusion. No gluing topology is imposed on Q. -/
def cuspDiskInclusion (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) :
    C(PuncturedDisk (cuspDiskRadius e), OrbitSurface Γ) where
  toFun w := cuspInclusion Γ γ ((cyclicCuspDiskHomeomorph P γ q hform hq e he).symm w).val
  continuous_toFun := (cuspInclusion Γ γ).continuous.comp
    (continuous_subtype_val.comp (cyclicCuspDiskHomeomorph P γ q hform hq e he).symm.continuous)

theorem cuspDiskInclusion_isOpenEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1/4) :
    IsOpenEmbedding (cuspDiskInclusion Γ γ P q hform hq e he) :=
  (cuspInclusion_isOpenEmbedding Γ γ hγne ht hprim e hesmall).comp
    (cyclicCuspDiskHomeomorph P γ q hform hq e he).symm.isOpenEmbedding

@[simp] theorem cuspDiskInclusion_projection (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (z : ℍ) (hz : z ∈ displacementRegion γ e) :
    cuspDiskInclusion Γ γ P q hform hq e he
      (cyclicCuspDiskHomeomorph P γ q hform hq e he
        ⟨OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z,
          (projection_mem_cyclicCusp γ e z).mpr hz⟩) = OrbitSurface.projection Γ z := by
  change cuspInclusion Γ γ (((cyclicCuspDiskHomeomorph P γ q hform hq e he).symm
    ((cyclicCuspDiskHomeomorph P γ q hform hq e he) _)).val) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Every original nonidentity parabolic has an ACTUAL punctured-disk cusp
chart in the same original Q. The primitive root/frame/period are supplied
by the existing geometry, not asked for as fresh assumptions. -/
theorem exists_actual_punctured_cusp_chart (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1/4) :
    ∃ (δ : Γ) (P : SL(2, ℝ)) (q : ℝ) (m : ℕ) (hq : q ≠ 0)
      (hform : inFrame P δ = unipotent q ∨ inFrame P δ = -unipotent q),
      0 < m ∧ γ = δ ^ m ∧
      IsOpenEmbedding (cuspDiskInclusion Γ δ P q hform hq e he) ∧
      ∀ (z : ℍ) (hz : z ∈ displacementRegion δ e),
        (cyclicCuspDiskHomeomorph P δ q hform hq e he
          ⟨OrbitSurface.projection (Subgroup.zpowers (δ : SL(2, ℝ))) z,
            (projection_mem_cyclicCusp δ e z).mpr hz⟩).val = upstairsCuspQ P q z ∧
        cuspDiskInclusion Γ δ P q hform hq e he
          (cyclicCuspDiskHomeomorph P δ q hform hq e he
            ⟨OrbitSurface.projection (Subgroup.zpowers (δ : SL(2, ℝ))) z,
              (projection_mem_cyclicCusp δ e z).mpr hz⟩) = OrbitSurface.projection Γ z := by
  obtain ⟨δ, P, q, m, hq, hm, hroot, htrace, hprim, hform, _⟩ :=
    exists_actual_embedded_parabolic_cusp Γ γ hγne ht e he hesmall
  have hδne : δ ≠ 1 := by
    intro hδ
    exact hγne (by simpa only [hδ, one_pow] using hroot)
  exact ⟨δ, P, q, m, hq, hform, hm, hroot,
    cuspDiskInclusion_isOpenEmbedding Γ δ hδne htrace hprim P q hform hq e he hesmall,
    fun z hz => ⟨cyclicCuspDiskHomeomorph_projection P δ q hform hq e he z hz,
      cuspDiskInclusion_projection Γ δ P q hform hq e he z hz⟩⟩

end WP.V5.Local.ConformalWitness.CuspPuncturedDisk

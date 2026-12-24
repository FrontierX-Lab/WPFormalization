import Papers.WP.Proof.Topology.PlanarMarkedPointMotion

/-! A boundary parameter change on a retained disk extends radially;
the interior punctures are then moved without changing the boundary. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set Function Filter Metric _root_.Topology
open scoped Topology

namespace WP.V5.BoundaryRelabelProposal

private abbrev UnitCircle := sphere (0 : ℂ) 1

private def unitDirection (x : ℂ) (hx : x ≠ 0) : UnitCircle :=
  ⟨‖x‖⁻¹ • x,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private theorem unitDirection_value (x : UnitCircle) : unitDirection x.val
    (fun h => by have hx := mem_sphere_zero_iff_norm.mp x.property; rw [h,norm_zero] at hx; norm_num at hx) = x := by
  apply Subtype.ext
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [mem_sphere_zero_iff_norm.mp x.property,inv_one,one_smul]

private def radialDiskMap (E : UnitCircle ≃ₜ UnitCircle) (x : ℂ) : ℂ :=
  if hx : x ≠ 0 then ‖x‖ • (E (unitDirection x hx)).val else 0

private theorem radialDiskMap_norm (E : UnitCircle ≃ₜ UnitCircle) (x : ℂ) :
    ‖radialDiskMap E x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [radialDiskMap,hx]
  · rw [radialDiskMap,dite_eq_left hx,norm_smul,mem_sphere_zero_iff_norm.mp (E _).property,
      mul_one,Real.norm_of_nonneg (norm_nonneg x)]

private theorem radialDiskMap_ne (E : UnitCircle ≃ₜ UnitCircle) {x : ℂ} (hx : x ≠ 0) :
    radialDiskMap E x ≠ 0 := by
  have he := radialDiskMap_norm E x
  intro h
  rw [h,norm_zero] at he
  exact hx (norm_eq_zero.mp he.symm)

private theorem radialDiskMap_continuous (E : UnitCircle ≃ₜ UnitCircle) :
    Continuous (radialDiskMap E) := by
  let Z : Set ℂ := {0}ᶜ
  have hZ : IsOpen Z := isOpen_compl_singleton
  have hInv : Continuous (fun x : Z => ‖x.val‖⁻¹) :=
    (continuous_norm.comp continuous_subtype_val).inv₀ (fun x => norm_ne_zero_iff.mpr x.property)
  have hDir : Continuous (fun x : Z => unitDirection x.val x.property) :=
    (hInv.smul continuous_subtype_val).subtype_mk _
  have hComp : Continuous (fun x : Z => ‖x.val‖ • (E (unitDirection x.val x.property)).val) :=
    (continuous_norm.comp continuous_subtype_val).smul
      (continuous_subtype_val.comp (E.continuous.comp hDir))
  have hNZ : ContinuousOn (radialDiskMap E) Z := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hComp.congr (fun x => by
      change ‖x.val‖ • (E (unitDirection x.val x.property)).val = radialDiskMap E x.val
      rw [radialDiskMap,dite_eq_left (show x.val ≠ 0 from x.property)])
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,show radialDiskMap E 0 = 0 by simp [radialDiskMap],
      tendsto_zero_iff_norm_tendsto_zero]
    have hNorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 ‖(0 : ℂ)‖) :=
      continuous_norm.continuousAt
    simpa only [radialDiskMap_norm,norm_zero] using hNorm
  · exact (hNZ x hx).continuousAt (hZ.mem_nhds hx)

private theorem radialDiskMap_apply_inverse (E : UnitCircle ≃ₜ UnitCircle) (x : ℂ) :
    radialDiskMap E.symm (radialDiskMap E x) = x := by
  by_cases hx : x = 0
  · subst x
    simp [radialDiskMap]
  · have hy := radialDiskMap_ne E hx
    have hd : unitDirection (radialDiskMap E x) hy = E (unitDirection x hx) := by
      apply Subtype.ext
      change ‖radialDiskMap E x‖⁻¹ • radialDiskMap E x = _
      rw [radialDiskMap_norm,radialDiskMap,dite_eq_left hx,smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),
        one_smul]
    rw [radialDiskMap,dite_eq_left hy,hd,E.symm_apply_apply,radialDiskMap_norm]
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

private def radialDiskHomeomorph (E : UnitCircle ≃ₜ UnitCircle) : ℂ ≃ₜ ℂ where
  toFun := radialDiskMap E
  invFun := radialDiskMap E.symm
  left_inv := radialDiskMap_apply_inverse E
  right_inv := radialDiskMap_apply_inverse E.symm
  continuous_toFun := radialDiskMap_continuous E
  continuous_invFun := radialDiskMap_continuous E.symm

private theorem radialDiskHomeomorph_on_circle (E : UnitCircle ≃ₜ UnitCircle) (z : UnitCircle) :
    radialDiskHomeomorph E z.val = (E z).val := by
  have hNorm := mem_sphere_zero_iff_norm.mp z.property
  have hNe : z.val ≠ 0 := fun h => by rw [h,norm_zero] at hNorm; norm_num at hNorm
  change radialDiskMap E z.val = _
  rw [radialDiskMap,dite_eq_left hNe,unitDirection_value,hNorm,one_smul]

/-- Prescribe the entire unit-circle map and any finite configuration
of interior marked points, with an ambient extension preserving the
closed disk. -/
theorem twice_punctured_disk_boundary_parameter_extension
    {ι : Type*} [Fintype ι] (E : UnitCircle ≃ₜ UnitCircle) (a b : ι → ℂ)
    (ha : Injective a) (hb : Injective b) (haD : ∀ i, ‖a i‖ < 1) (hbD : ∀ i, ‖b i‖ < 1) :
    ∃ J : ℂ ≃ₜ ℂ, (∀ x, ‖J x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      (∀ z : UnitCircle, J z.val = (E z).val) ∧ ∀ i, J (a i) = b i := by
  let A := radialDiskHomeomorph E
  have hA (z : ℂ) : ‖A z‖ = ‖z‖ := radialDiskMap_norm E z
  have hInA : ∀ i, A (a i) ∈ ball (0 : ℂ) 1 \ (∅ : Set ℂ) := by
    intro i
    refine ⟨?_,notMem_empty _⟩
    rw [mem_ball_zero_iff,hA]
    exact haD i
  have hInB : ∀ i, b i ∈ ball (0 : ℂ) 1 \ (∅ : Set ℂ) := fun i =>
    ⟨mem_ball_zero_iff.mpr (hbD i),notMem_empty _⟩
  obtain ⟨S,K,_,hK,hFix,hMotion⟩ :=
    WP.Topology.PlanarMarkedPointMotion.exists_unit_disk_homeomorph_matching_marks ∅ finite_empty
      (A ∘ a) b (A.injective.comp ha) hb hInA hInB
  let J := A.trans S
  have hOutside {x : ℂ} (hx : 1 ≤ ‖x‖) : S x = x :=
    hFix (fun h => hx.not_gt (mem_ball_zero_iff.mp (hK h).1))
  have hS (x : ℂ) : ‖S x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    constructor
    · intro h
      by_contra! hX
      exact hX.not_ge (hOutside hX.le ▸ h)
    · intro hx
      by_contra! h
      have hSx : S (S x) = S x := hOutside h.le
      have he : S x = x := S.injective hSx
      exact h.not_ge (he.symm ▸ hx)
  refine ⟨J,fun x => (hS (A x)).trans (by rw [hA]),?_,hMotion⟩
  intro z
  change S (A z.val) = _
  rw [radialDiskHomeomorph_on_circle]
  exact hOutside (mem_sphere_zero_iff_norm.mp (E z).property).ge

#print axioms twice_punctured_disk_boundary_parameter_extension

end WP.V5.BoundaryRelabelProposal

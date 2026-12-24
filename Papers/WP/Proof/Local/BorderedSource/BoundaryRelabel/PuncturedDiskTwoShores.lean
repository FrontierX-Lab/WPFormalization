import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PuncturedDiskBoundaryCoordinates
import Papers.WP.Proof.External.PantsFamily
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedFourPunctureReplacement

/-! The two punctured disks used to assemble the four-ended plane are
its closed inner and outer shores, with the same unit-circle parameters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set Function Metric _root_.Topology
open WP.External.PantsCluster

namespace WP.V5.BoundaryRelabelProposal

private abbrev UnitCircle := sphere (0 : ℂ) 1

/-- The four-ended plane with one separating waist exactly the unit circle. -/
def fourEndedUnitPlane : Set ℂ := {x | x ≠ (-2/3 : ℂ) ∧ x ≠ (2/3 : ℂ) ∧ x ≠ (2 : ℂ)}

def fourEndedInner : Set fourEndedUnitPlane := {x | ‖x.val‖ ≤ 1}
def fourEndedOuter : Set fourEndedUnitPlane := {x | 1 ≤ ‖x.val‖}

private def markedDisk (a b : ℂ) : Set ℂ := {z | ‖z‖ ≤ 1 ∧ z ≠ a ∧ z ≠ b}

private def markedDiskChange (J : ℂ ≃ₜ ℂ) {a b c d : ℂ}
    (hNorm : ∀ x, ‖J x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (ha : J a = c) (hb : J b = d) :
    markedDisk a b ≃ₜ markedDisk c d :=
  J.subtype (fun x => by
    change (‖x‖ ≤ 1 ∧ x ≠ a ∧ x ≠ b) ↔ (‖J x‖ ≤ 1 ∧ J x ≠ c ∧ J x ≠ d)
    rw [hNorm,← ha,← hb]
    exact and_congr_right fun _ =>
      and_congr (not_congr J.injective.eq_iff.symm) (not_congr J.injective.eq_iff.symm))

private theorem norm_two_thirds : ‖(2/3 : ℂ)‖ = 2/3 := by
  have h : (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) := by norm_num
  rw [h,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
private theorem norm_half : ‖(1/2 : ℂ)‖ = 1/2 := by
  have h : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by norm_num
  rw [h,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]

private def innerMarkedDisk : markedDisk (2/3) (-2/3) ≃ₜ fourEndedInner where
  toFun p := ⟨⟨p.val,p.property.2.2,p.property.2.1,fun h => by
    have hp := p.property.1
    rw [h] at hp
    norm_num at hp⟩,p.property.1⟩
  invFun p := ⟨p.val.val,p.property,p.val.property.2.1,p.val.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def radialInversion (z : ℂ) : ℂ := (‖z‖⁻¹)^2 • z

private theorem radialInversion_norm (z : ℂ) (hz : z ≠ 0) :
    ‖radialInversion z‖ = ‖z‖⁻¹ := by
  unfold radialInversion
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),pow_two,mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),mul_one]

private theorem radialInversion_ne (z : ℂ) (hz : z ≠ 0) : radialInversion z ≠ 0 := by
  intro h
  have he := radialInversion_norm z hz
  rw [h,norm_zero] at he
  exact (inv_ne_zero (norm_ne_zero_iff.mpr hz)) he.symm

private theorem radialInversion_involutive (z : ℂ) (hz : z ≠ 0) :
    radialInversion (radialInversion z) = z := by
  unfold radialInversion at ⊢
  rw [show ‖(‖z‖⁻¹)^2 • z‖ = ‖z‖⁻¹ from radialInversion_norm z hz,inv_inv,smul_smul,
    ← mul_pow,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_pow,one_smul]

private theorem radialInversion_on_circle (z : ℂ) (hz : ‖z‖ = 1) : radialInversion z = z := by
  rw [radialInversion,hz,inv_one,one_pow,one_smul]

private theorem radialInversion_half : radialInversion (1/2 : ℂ) = 2 := by
  rw [radialInversion,norm_half]
  norm_num [Complex.real_smul]

private theorem radialInversion_two : radialInversion (2 : ℂ) = 1/2 := by
  have h : (1/2 : ℂ) ≠ 0 := by norm_num
  exact (congrArg radialInversion radialInversion_half).symm.trans (radialInversion_involutive _ h)

private theorem continuousOn_radialInversion : ContinuousOn radialInversion {z | z ≠ (0 : ℂ)} := by
  have hInv : ContinuousOn (fun z : ℂ => ‖z‖⁻¹) {z | z ≠ (0 : ℂ)} :=
    continuous_norm.continuousOn.inv₀ (fun z hz => norm_ne_zero_iff.mpr hz)
  exact (hInv.pow 2).smul continuous_id.continuousOn

private def outerMarkedDisk : markedDisk 0 (1/2) ≃ₜ fourEndedOuter where
  toFun p := by
    have h : 1 ≤ ‖radialInversion p.val‖ := by
      rw [radialInversion_norm _ p.property.2.1]
      exact (one_le_inv₀ (norm_pos_iff.mpr p.property.2.1)).mpr p.property.1
    refine ⟨⟨radialInversion p.val,?_,?_,?_⟩,h⟩
    · intro he
      rw [he,show (-2/3 : ℂ) = -(2/3 : ℂ) by ring,norm_neg,norm_two_thirds] at h
      norm_num at h
    · intro he
      rw [he,norm_two_thirds] at h
      norm_num at h
    · intro he
      exact p.property.2.2 ((radialInversion_involutive _ p.property.2.1).symm.trans
        ((congrArg radialInversion he).trans radialInversion_two))
  invFun p := by
    have hNe : p.val.val ≠ 0 := fun hz => by
      have hp : 1 ≤ ‖p.val.val‖ := p.property
      rw [hz,norm_zero] at hp
      norm_num at hp
    refine ⟨radialInversion p.val.val,?_,radialInversion_ne _ hNe,?_⟩
    · rw [radialInversion_norm _ hNe]
      exact (inv_le_one₀ (norm_pos_iff.mpr hNe)).mpr p.property
    · intro he
      exact p.val.property.2.2 ((radialInversion_involutive _ hNe).symm.trans
        ((congrArg radialInversion he).trans radialInversion_half))
  left_inv p := Subtype.ext (radialInversion_involutive p.val p.property.2.1)
  right_inv p := by
    have hNe : p.val.val ≠ 0 := fun hz => by
      have hp : 1 ≤ ‖p.val.val‖ := p.property
      rw [hz,norm_zero] at hp
      norm_num at hp
    exact Subtype.ext (Subtype.ext (radialInversion_involutive p.val.val hNe))
  continuous_toFun := by
    have hC : Continuous (fun p : markedDisk 0 (1/2) => radialInversion p.val) :=
      continuousOn_radialInversion.comp_continuous continuous_subtype_val (fun p => p.property.2.1)
    exact (hC.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hC : Continuous (fun p : fourEndedOuter => radialInversion p.val.val) :=
      continuousOn_radialInversion.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun p hz => by
          have hp : 1 ≤ ‖p.val.val‖ := p.property
          change p.val.val = 0 at hz
          rw [hz,norm_zero] at hp
          norm_num at hp)
    exact hC.subtype_mk _

private theorem stockMark_injective : Injective (![1/2,-(1/2)] : Fin 2 → ℂ) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num at h

/-- The interior disk can fix its full circle while moving its punctures
to the original two labels in the bounded shore. -/
theorem four_ended_inner_disk_coordinates_with_marked_extension :
    ∃ (e : TwicePuncturedDisk ≃ₜ fourEndedInner) (J : ℂ ≃ₜ ℂ),
      (∀ x : TwicePuncturedDisk, ‖x.val‖ = 1 → (e x).val.val = x.val) ∧
      J (1/2) = 2/3 ∧ J (-(1/2)) = -2/3 ∧
      ∀ x : TwicePuncturedDisk, (e x).val.val = J x.val := by
  let a : Fin 2 → ℂ := ![1/2,-(1/2)]
  let b : Fin 2 → ℂ := ![2/3,-2/3]
  have hb : Injective b := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | norm_num [b] at h
  have haD (i : Fin 2) : ‖a i‖ < 1 := by
    fin_cases i <;> norm_num [a,norm_half]
  have hbD (i : Fin 2) : ‖b i‖ < 1 := by
    fin_cases i <;> norm_num [b,norm_two_thirds]
  obtain ⟨J,hJ,hCircle,hMarks⟩ := twice_punctured_disk_boundary_parameter_extension
    (Homeomorph.refl _) a b stockMark_injective hb haD hbD
  let e : TwicePuncturedDisk ≃ₜ fourEndedInner :=
    (markedDiskChange J hJ (hMarks 0) (hMarks 1)).trans innerMarkedDisk
  refine ⟨e,J,fun x hx => ?_,hMarks 0,hMarks 1,fun _ => rfl⟩
  change J x.val = x.val
  exact hCircle ⟨x.val,mem_sphere_zero_iff_norm.mpr hx⟩

theorem four_ended_inner_disk_coordinates :
    ∃ e : TwicePuncturedDisk ≃ₜ fourEndedInner,
      ∀ x : TwicePuncturedDisk, ‖x.val‖ = 1 → (e x).val.val = x.val := by
  obtain ⟨e,_,he,_,_,_⟩ := four_ended_inner_disk_coordinates_with_marked_extension
  exact ⟨e,he⟩

/-- The exterior disk carries exactly the prescribed circle map and
has its other finite puncture at the original exterior label. -/
theorem four_ended_outer_disk_coordinates_with_marked_extension (E : UnitCircle ≃ₜ UnitCircle) :
    ∃ (e : TwicePuncturedDisk ≃ₜ fourEndedOuter) (J : ℂ ≃ₜ ℂ),
      (∀ (x : TwicePuncturedDisk) (hx : ‖x.val‖ = 1),
        (e x).val.val = (E ⟨x.val,mem_sphere_zero_iff_norm.mpr hx⟩).val) ∧
      J (1/2) = 0 ∧ J (-(1/2)) = 1/2 ∧
      ∀ x : TwicePuncturedDisk, (e x).val.val = (‖J x.val‖⁻¹)^2 • J x.val := by
  let a : Fin 2 → ℂ := ![1/2,-(1/2)]
  let b : Fin 2 → ℂ := ![0,1/2]
  have hb : Injective b := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | norm_num [b] at h
  have haD (i : Fin 2) : ‖a i‖ < 1 := by
    fin_cases i <;> norm_num [a,norm_half]
  have hbD (i : Fin 2) : ‖b i‖ < 1 := by
    fin_cases i <;> norm_num [b,norm_half]
  obtain ⟨J,hJ,hCircle,hMarks⟩ := twice_punctured_disk_boundary_parameter_extension
    E a b stockMark_injective hb haD hbD
  let e : TwicePuncturedDisk ≃ₜ fourEndedOuter :=
    (markedDiskChange J hJ (hMarks 0) (hMarks 1)).trans outerMarkedDisk
  refine ⟨e,J,fun x hx => ?_,hMarks 0,hMarks 1,fun _ => rfl⟩
  let z : UnitCircle := ⟨x.val,mem_sphere_zero_iff_norm.mpr hx⟩
  change radialInversion (J x.val) = (E z).val
  rw [show J x.val = (E z).val from hCircle z]
  exact radialInversion_on_circle _ (mem_sphere_zero_iff_norm.mp (E z).property)

theorem four_ended_outer_disk_coordinates (E : UnitCircle ≃ₜ UnitCircle) :
    ∃ e : TwicePuncturedDisk ≃ₜ fourEndedOuter,
      ∀ (x : TwicePuncturedDisk) (hx : ‖x.val‖ = 1),
        (e x).val.val = (E ⟨x.val,mem_sphere_zero_iff_norm.mpr hx⟩).val := by
  obtain ⟨e,_,he,_,_,_⟩ := four_ended_outer_disk_coordinates_with_marked_extension E
  exact ⟨e,he⟩

/-- The unit-waist model has the exact three specified finite marks of
the stock crossing model, in the affine coordinates of its left circle. -/
def unitFourPuncturePlaneHomeomorph : fourEndedUnitPlane ≃ₜ fourPuncturePlane :=
  leftCircleCoordinates.subtype fun x => by
    have h₀ : leftCircleCoordinates (-2/3) = -1 := by
      change ((-1/2 : ℝ) : ℂ) + (3/4 : ℝ) • (-2/3 : ℂ) = _
      norm_num [Complex.real_smul]
    have h₁ : leftCircleCoordinates (2/3) = 0 := by
      change ((-1/2 : ℝ) : ℂ) + (3/4 : ℝ) • (2/3 : ℂ) = _
      norm_num [Complex.real_smul]
    have h₂ : leftCircleCoordinates 2 = 1 := by
      change ((-1/2 : ℝ) : ℂ) + (3/4 : ℝ) • (2 : ℂ) = _
      norm_num [Complex.real_smul]
    have he (y) : x ≠ y ↔ leftCircleCoordinates x ≠ leftCircleCoordinates y :=
      not_congr leftCircleCoordinates.injective.eq_iff.symm
    exact (and_congr (he _) (and_congr (he _) (he _))).trans
      (by rw [h₀,h₁,h₂]; rfl)

theorem unitFourPuncturePlaneHomeomorph_seam (x : fourEndedUnitPlane) :
    ‖x.val‖ = 1 ↔ (unitFourPuncturePlaneHomeomorph x).val ∈ leftFourPunctureCircle := by
  change ‖x.val‖ = 1 ↔ leftCircleCoordinates x.val ∈ leftFourPunctureCircle
  rw [← left_circle_eq_image,leftCircleCoordinates.injective.mem_set_image,mem_sphere_zero_iff_norm]

#print axioms four_ended_inner_disk_coordinates_with_marked_extension
#print axioms four_ended_outer_disk_coordinates_with_marked_extension
#print axioms four_ended_inner_disk_coordinates
#print axioms four_ended_outer_disk_coordinates

end WP.V5.BoundaryRelabelProposal

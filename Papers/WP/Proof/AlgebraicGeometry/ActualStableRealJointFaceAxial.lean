import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceParabolic

/-! Compact peripheral frames along positive paths and their zero endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal


open WP.V5.Local.CoreMarking

private theorem upper_expand (L : ℝ) (hL : 0 < L) :
    let a := Real.exp (L/2)
    let u := unipotent (-(a - a⁻¹)⁻¹)
    u * D L * u⁻¹ = upper L 1 := by
  intro a u
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (half_pos hL)
  have h : a - a⁻¹ ≠ 0 := (sub_pos.mpr ((inv_lt_one_of_one_lt₀ ha).trans ha)).ne'
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change u.val * (D L).val = (upper L 1).val * u.val
  have hm : -((a - a⁻¹)⁻¹ * a⁻¹) = -(a * (a - a⁻¹)⁻¹) + 1 := by
    linear_combination inv_mul_cancel₀ h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u,unipotent,diagonal_val,upper,Matrix.mul_apply,Fin.sum_univ_two,show
      Real.exp (L/2) = a from rfl,hm]

def Good (A : PSL2) : Prop := IsAxial A ∨ IsParabolicPSL A ∧ PositiveParabolicPSL A

variable {X : Type*} [TopologicalSpace X] {A : X → PSL2} {x : X} {L : X → ℝ}

theorem upper_frame (ha : ContinuousAt A x) (hl : ContinuousAt L x) (h : Good (A x))
    (hℓ : ∀ z, IsAxial (A z) → physicalLength (A z) = L z) :
    ∃ C : X → PSL2, ContinuousAt C x ∧
      ∀ᶠ z in 𝓝 x, IsAxial (A z) → physicalLength (A z) = L z →
        A z = C z * q (upper (L z) 1) * (C z)⁻¹ := by
  rcases h with h|⟨hc,hp⟩
  · obtain ⟨F,hF,hF'⟩ := actual_axial_frame_continuous_locally ha h
    let a (t : ℝ) := Real.exp (t/2)
    let p (t : ℝ) := -(a t - (a t)⁻¹)⁻¹
    let u (t : ℝ) := unipotent (p t)
    let W (z : X) := physicalLength (A z)
    have hw : ∀ᶠ z in 𝓝 x, 0 < W z ∧ A z = q (F z) * q (D (W z)) * (q (F z))⁻¹ := by
      filter_upwards [hF'] with z hz
      obtain ⟨l,hl',he⟩ := hz
      have he' : W z = l := by
        unfold W
        rw [he,physicalLength_conjugate]
        change translationLength (D l) = l
        rw [translationLength_diagonal,abs_of_pos hl']
      rw [he']
      exact ⟨hl',he⟩
    have hW : ContinuousAt W x := by
      apply hl.congr
      filter_upwards [hw] with z hz
      exact (hℓ z (hz.2.symm ▸ SupportConjugation.isAxial_conjugate _ _
        (isAxial_actual_positive_diagonal _ hz.1))).symm
    have hc : ContinuousAt (fun z => u (W z)) x := by
      have hm : ContinuousAt (fun z => a (W z)) x :=
        Real.continuous_exp.continuousAt.comp' (hW.div_const 2)
      have hp := Real.one_lt_exp_iff.mpr (half_pos hw.self_of_nhds.1)
      have hn : a (W x) - (a (W x))⁻¹ ≠ 0 :=
        (sub_pos.mpr ((inv_lt_one_of_one_lt₀ hp).trans hp)).ne'
      have hc : ContinuousAt (fun z => p (W z)) x :=
        ((hm.sub (hm.inv₀ (Real.exp_pos _).ne')).inv₀ hn).neg
      have hv : Continuous (fun t : ℝ => unipotent t) := by
        apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
        refine continuous_pi fun i => continuous_pi fun j => ?_
        fin_cases i <;> fin_cases j <;> dsimp [unipotent] <;> fun_prop
      exact hv.continuousAt.comp' hc
    refine ⟨fun z => q (F z * (u (W z))⁻¹),
      QuotientGroup.continuous_mk.continuousAt.comp' (hF.mul hc.inv),?_⟩
    filter_upwards [hw] with z hz
    intro _ he
    change W z = L z at he
    rw [← he,← upper_expand _ hz.1]
    change A z = q (F z * (u (W z))⁻¹) * q (u (W z) * D (W z) * (u (W z))⁻¹) *
      (q (F z * (u (W z))⁻¹))⁻¹
    simp only [map_mul,map_inv]
    exact hz.2.trans (by group)
  exact cusp_frame ha hl hc hp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

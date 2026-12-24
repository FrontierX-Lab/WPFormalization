import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndRadialDescent
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame
import Papers.WP.Proof.Geometry.ProjectedDisplacementClosed

/-! The regular Green cutoffs use the normalized height of the original
unit cusp, with support and plateau controlled by its actual horoballs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledWeightCocycle

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem mobiusComplex_smul (P : SL(2, ℝ)) (x : ℍ) :
    mobiusComplex P (x : ℂ) = ((P • x : ℍ) : ℂ) := by
  unfold mobiusComplex
  rw [UpperHalfPlane.ofComplex_apply]

private theorem contDiffOn_mobiusComplex (P : SL(2, ℝ)) :
    ContDiffOn ℝ ∞ (mobiusComplex P) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  let x : ℍ := ⟨z,hz⟩
  have h : AnalyticAt ℂ (mobiusComplex P) (x : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) x
  exact (h.contDiffAt.restrict_scalars ℝ).contDiffWithinAt

private theorem unitHeight_strictAntitoneOn : StrictAntiOn uniformHeight (Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hab) (by norm_num))

private theorem classUnitFrame_height_zpow (c : ParabolicCuspClass Γ) (n : ℤ) (x : ℍ) :
    ((classUnitFrame Γ c)⁻¹ • (((cuspClassPrimitive Γ c).val : SL(2, ℝ)) ^ n • x)).im =
      ((classUnitFrame Γ c)⁻¹ • x).im := by
  let P := cuspClassFrame Γ c
  let b := cuspClassShift Γ c
  have h := framed_parabolic_zpow P (cuspClassPrimitive Γ c).val b
    (cuspClassFrame_form Γ c) n (P⁻¹ • x)
  rw [smul_inv_smul] at h
  rw [classUnitFrame_height Γ c,classUnitFrame_height Γ c,h,inv_smul_smul]
  simp only [UpperHalfPlane.vadd_im,P]

/-- The radial data required by the actual squared partition are realized
on each original primitive cusp class at three nested physical heights. -/
theorem exists_actual_unit_cusp_radial_plateaus (c : ParabolicCuspClass Γ)
    (e₀ e₁ e₂ : ℝ) (he₂ : 0 < e₂) (he₂₁ : e₂ < e₁) (he₁₀ : e₁ < e₀) (he₀ : e₀ ≤ 1 / 4) :
    let O := cuspClassRegionAt Γ e₀ c
    let K := closedDisplacementImage Γ (cuspClassPrimitive Γ c).val (2 * e₁)
    let D := cuspClassRegionAt Γ e₂ c
    ∃ r : OrbitSurface Γ → ℝ,
      IsOpen O ∧ IsClosed K ∧ K ⊆ O ∧ D ⊆ O ∧ uniformHeight e₁ < uniformHeight e₂ ∧
      ContDiffOn ℝ ∞ (actualRadialUpperLift Γ r) (actualRadialUpstairsChart Γ O) ∧
      (∀ q ∈ O, q ∉ K → r q ≤ uniformHeight e₁) ∧
      (∀ q ∈ D, uniformHeight e₂ ≤ r q) ∧
      ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val e₀,
        r (OrbitSurface.projection Γ x) = ((classUnitFrame Γ c)⁻¹ • x).im := by
  dsimp only
  let d := (cuspClassPrimitive Γ c).val
  let P := classUnitFrame Γ c
  let V := displacementRegion d e₀
  let f (z : ℂ) := (mobiusComplex P⁻¹ z).im
  let r := actualDescendedEndRadial Γ V f
  let K := closedDisplacementImage Γ d (2 * e₁)
  have he₁ : 0 < e₁ := he₂.trans he₂₁
  have hV : IsOpen V := isOpen_displacementRegion d e₀
  have hf : ContDiffOn ℝ ∞ f (((↑) : ℍ → ℂ) '' V) :=
    (Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_mobiusComplex P⁻¹)).mono
      (by rintro _ ⟨x,_,rfl⟩; exact x.im_pos)
  have hRead (x : ℍ) : f (x : ℂ) = (P⁻¹ • x).im := by
    dsimp only [f]
    rw [mobiusComplex_smul]
    rfl
  have hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      f (x : ℂ) = f (y : ℂ) := by
    intro x hx y hy he
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp he
    have hd := (cuspClassPrimitive Γ c).property
    have hy' : (g : SL(2, ℝ)) • x ∈ V := hg.symm ▸ hy
    obtain ⟨n,hn⟩ := parabolic_identification_is_power Γ d hd.1 hd.2.1 hd.2.2 e₀ he₀ g x hx hy'
    change (g : SL(2, ℝ)) • x = y at hg
    rw [hn,Subgroup.coe_zpow] at hg
    rw [hRead,hRead,← hg]
    exact (classUnitFrame_height_zpow Γ c n x).symm
  have hR (x : ℍ) (hx : x ∈ V) : r (OrbitSurface.projection Γ x) = (P⁻¹ • x).im :=
    (actualDescendedEndRadial_projection Γ V f hFibre x hx).trans (hRead x)
  rw [cuspClassRegionAt_representative Γ e₀ c,cuspClassRegionAt_representative Γ e₂ c]
  refine ⟨r,isOpen_cuspRegion Γ e₀ d,isClosed_closedDisplacementImage Γ d _,?_,?_,
    unitHeight_strictAntitoneOn he₂ he₁ he₂₁,
    contDiffOn_actualDescendedEndRadial Γ V hV f hf hFibre,?_,?_,hR⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : dist x ((d : SL(2, ℝ)) • x) ≤ 2 * e₁ := hx
    have hx₀ : x ∈ V := hx'.trans_lt (by linarith)
    exact ⟨x,hx₀,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : dist x ((d : SL(2, ℝ)) • x) < 2 * e₂ := hx
    have hx₀ : x ∈ V := hx'.trans (by linarith)
    exact ⟨x,hx₀,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ hNot
    rw [hR x hx]
    apply le_of_not_ge
    intro hK
    apply hNot
    exact ⟨x,(classUnitFrame_closed_displacement_iff Γ c x e₁ he₁).mpr hK,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hx' : dist x ((d : SL(2, ℝ)) • x) < 2 * e₂ := hx
    have hx₀ : x ∈ V := hx'.trans (by linarith)
    rw [hR x hx₀]
    exact ((classUnitFrame_displacement_iff Γ c x e₂ he₂).mp hx).le

end WP.V5.Spectral.SchulzeExact

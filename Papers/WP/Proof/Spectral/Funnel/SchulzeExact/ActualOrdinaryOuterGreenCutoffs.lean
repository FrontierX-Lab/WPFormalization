import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspRadialPlateaus

/-! The complete ordinary cusp uses two original spatial cutoffs
outside the inner Green observer, with fixed separated height bands. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_uniform_cusp_height_strict {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    uniformHeight v < uniformHeight u := by
  unfold uniformHeight
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hu))
    (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr huv) (by norm_num))

/-- One literal unit cusp radial cutoff is a smooth quotient function
whose support stays in its own original embedded cusp. -/
theorem exists_actual_ordinary_outer_green_cutoff (c : ParabolicCuspClass Γ) (d e m : ℝ)
    (he : 0 < e) (hem : e < m) (hmd : m < d) (hd : d ≤ 1 / 4) :
    ∃ κ : OrbitSurface Γ → ℝ, Continuous κ ∧ tsupport κ ⊆ cuspClassRegionAt Γ d c ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (κ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val d,
        κ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (uniformHeight m)
          (uniformHeight e) ((classUnitFrame Γ c)⁻¹ • x).im := by
  obtain ⟨r,hO,hK,hKO,_,hAB,hr,hLeft,_,hRead⟩ :=
    exists_actual_unit_cusp_radial_plateaus Γ c d m e he hem hmd hd
  obtain ⟨κ,hκ,hSupp,hSmooth,hOn,_⟩ := exists_actual_embedded_radial_cutoff Γ _ _ hO hK hKO
    r (uniformHeight m) (uniformHeight e) hAB hr hLeft
  refine ⟨κ,hκ,hSupp.trans hKO,hSmooth,fun x hx => ?_⟩
  have hxQ : OrbitSurface.projection Γ x ∈ cuspClassRegionAt Γ d c := by
    rw [cuspClassRegionAt_representative]
    exact ⟨x,hx,rfl⟩
  rw [hOn _ hxQ,hRead x hx]

set_option maxHeartbeats 900000 in
-- The comparison of plateau levels takes place in the same original fixed unit cusp frame.
/-- Two smooth original unit-cusp cutoffs can be nested around the
actual inner Green observation throughout its exact embedded end. -/
theorem exists_actual_nested_ordinary_green_cutoffs
    (c : ParabolicCuspClass Γ) (d e m e₁ m₁ e₂ m₂ : ℝ)
    (he : 0 < e) (hem : e < m) (hme₁ : m < e₁) (he₁m₁ : e₁ < m₁)
    (hm₁e₂ : m₁ < e₂) (he₂m₂ : e₂ < m₂) (hm₂d : m₂ < d) (hd : d ≤ 1 / 4)
    (J : OrbitSurface Γ → ℝ) (hJ : tsupport J ⊆ cuspClassRegionAt Γ d c)
    (hJRead : ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val d,
      J (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (uniformHeight m)
        (uniformHeight e) ((classUnitFrame Γ c)⁻¹ • x).im) :
    let Good (a b : ℝ) (u : OrbitSurface Γ → ℝ) :=
      Continuous u ∧ tsupport u ⊆ cuspClassRegionAt Γ d c ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val d,
        u (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (uniformHeight b)
          (uniformHeight a) ((classUnitFrame Γ c)⁻¹ • x).im
    ∃ κ X : OrbitSurface Γ → ℝ, Good e₁ m₁ κ ∧ Good e₂ m₂ X ∧
      (∀ q ∈ tsupport J, κ q = 1) ∧ ∀ q ∈ tsupport κ, X q = 1 := by
  intro Good
  have hm := he.trans hem
  have he₁ := hm.trans hme₁
  have hm₁ := he₁.trans he₁m₁
  have he₂ := hm₁.trans hm₁e₂
  obtain ⟨κ,hκ,hκSupp,hκSmooth,hκRead⟩ := exists_actual_ordinary_outer_green_cutoff Γ c d e₁ m₁
    he₁ he₁m₁ (hm₁e₂.trans (he₂m₂.trans hm₂d)) hd
  obtain ⟨X,hX,hXSupp,hXSmooth,hXRead⟩ := exists_actual_ordinary_outer_green_cutoff Γ c d e₂ m₂
    he₂ he₂m₂ hm₂d hd
  let O := cuspClassRegionAt Γ d c
  obtain ⟨r,_,_,_,_,_,_,_,_,hRead⟩ := exists_actual_unit_cusp_radial_plateaus Γ c d m e
    he hem (hme₁.trans (he₁m₁.trans (hm₁e₂.trans (he₂m₂.trans hm₂d)))) hd
  have hORead (u : OrbitSurface Γ → ℝ) (a b : ℝ)
      (hU : ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val d,
        u (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (uniformHeight b)
          (uniformHeight a) ((classUnitFrame Γ c)⁻¹ • x).im) :
      ∀ q ∈ O, u q = physicalEndExteriorCutoff (uniformHeight b) (uniformHeight a) (r q) := by
    intro q hq
    change q ∈ cuspClassRegionAt Γ d c at hq
    rw [cuspClassRegionAt_representative] at hq
    obtain ⟨x,hx,rfl⟩ := hq
    rw [hU x hx,hRead x hx]
  refine ⟨κ,X,⟨hκ,hκSupp,hκSmooth,hκRead⟩,⟨hX,hXSupp,hXSmooth,hXRead⟩,?_,?_⟩
  · exact actual_radial_cutoff_one_on_inner_support Γ O r _ _ _ _
      (actual_uniform_cusp_height_strict he hem) (actual_uniform_cusp_height_strict he₁ he₁m₁)
      (actual_uniform_cusp_height_strict hm hme₁).le J κ hκ hJ
      (hORead J e m hJRead) (hORead κ e₁ m₁ hκRead)
  · exact actual_radial_cutoff_one_on_inner_support Γ O r _ _ _ _
      (actual_uniform_cusp_height_strict he₁ he₁m₁) (actual_uniform_cusp_height_strict he₂ he₂m₂)
      (actual_uniform_cusp_height_strict hm₁ hm₁e₂).le κ X hX hκSupp
      (hORead κ e₁ m₁ hκRead) (hORead X e₂ m₂ hXRead)

end WP.V5.Spectral.SchulzeExact

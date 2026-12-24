import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspRadialPlateaus

/-! The two original marked cutoff levels have the same signed physical
meaning on the limiting width-one cusp as on the short marked waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 950000 in
-- The signed radial parameter is the original inverse physical height in the cusp.
/-- A signed-area radial cutoff on an actual unit cusp has a smooth
original extension by zero outside its own embedded region. -/
theorem exists_actual_signed_unit_cusp_outer_green_cutoff (c : ParabolicCuspClass Γ)
    (A B : ℝ) (hB : 0 < B) (hBA : B < A) (hACap : A < 2 * Real.sinh (1 / 4)) :
    ∃ κ : OrbitSurface Γ → ℝ, Continuous κ ∧ tsupport κ ⊆ cuspClassRegionAt Γ (1 / 4) c ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (κ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4),
        κ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (-A) (-B)
          (-1 / ((classUnitFrame Γ c)⁻¹ • x).im) := by
  let e := Real.arsinh (B / 2)
  let m := Real.arsinh (A / 2)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (half_pos hB)
  have hem : e < m := by
    apply Real.arsinh_strictMono
    change B / 2 < A / 2
    linarith
  have hm : m < 1 / 4 := by
    apply Real.sinh_lt_sinh.mp
    change Real.sinh (Real.arsinh (A / 2)) < Real.sinh (1 / 4)
    rw [Real.sinh_arsinh]
    linarith
  have hA : 0 < A := hB.trans hBA
  obtain ⟨r,hO,hK,hKO,_,_,hr,hLeft,_,hRead⟩ :=
    exists_actual_unit_cusp_radial_plateaus Γ c (1 / 4) m e he hem hm le_rfl
  let O := cuspClassRegionAt Γ (1 / 4) c
  let f (q : OrbitSurface Γ) := -1 / r q
  have hHeight (q : OrbitSurface Γ) (hq : q ∈ O) : 0 < r q := by
    change q ∈ cuspClassRegionAt Γ (1 / 4) c at hq
    rw [cuspClassRegionAt_representative] at hq
    obtain ⟨x,hx,rfl⟩ := hq
    rw [hRead x hx]
    exact ((classUnitFrame Γ c)⁻¹ • x).im_pos
  have hLift {v : OrbitSurface Γ → ℝ} (x : ℍ) :
      actualRadialUpperLift Γ v (x : ℂ) = v (OrbitSurface.projection Γ x) := by
    rw [actualRadialUpperLift,dite_eq_left (show 0 < (x : ℂ).im from x.im_pos)]
  have hf : ContDiffOn ℝ ∞ (actualRadialUpperLift Γ f) (actualRadialUpstairsChart Γ O) := by
    have h := (contDiffOn_const (c := (-1 : ℝ))).div hr (by
      rintro _ ⟨x,hx,rfl⟩
      rw [hLift]
      exact (hHeight _ hx).ne')
    apply h.congr
    rintro _ ⟨x,_,rfl⟩
    rw [hLift,Pi.div_apply,hLift]
  have hmHeight : uniformHeight m = A⁻¹ := by
    unfold uniformHeight m
    rw [Real.sinh_arsinh,show 2 * (A / 2) = A by ring,one_div]
  have hLeft' (q : OrbitSurface Γ) (hq : q ∈ O) (hqK : q ∉
      WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ (cuspClassPrimitive Γ c).val (2 * m)) :
      f q ≤ -A := by
    have hR := hLeft q hq hqK
    rw [hmHeight] at hR
    have hInv : A ≤ (r q)⁻¹ := by
      simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hA) (hHeight q hq)).mpr hR
    simpa only [f,neg_div,one_div] using neg_le_neg hInv
  obtain ⟨κ,hκ,hKS,hSmooth,hOn,_⟩ := exists_actual_embedded_radial_cutoff Γ O _ hO hK hKO f
    (-A) (-B) (neg_lt_neg hBA) hf hLeft'
  refine ⟨κ,hκ,hKS.trans hKO,hSmooth,fun x hx => ?_⟩
  have hq : OrbitSurface.projection Γ x ∈ O := by
    change OrbitSurface.projection Γ x ∈ cuspClassRegionAt Γ (1/4) c
    rw [cuspClassRegionAt_representative]
    exact ⟨x,hx,rfl⟩
  rw [hOn _ hq]
  dsimp only [f]
  rw [hRead x hx]

/-- The newly formed marked cusp uses the same pair of fixed outer
transition levels as the original positive short-waist end. -/
theorem exists_actual_nested_zero_marked_green_cutoffs (c : ParabolicCuspClass Γ) :
    let O := cuspClassRegionAt Γ (1 / 4) c
    let Good (A B : ℝ) (κ : OrbitSurface Γ → ℝ) := Continuous κ ∧ tsupport κ ⊆ O ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (κ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4),
        κ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff (-A) (-B)
          (-1 / ((classUnitFrame Γ c)⁻¹ • x).im)
    ∃ κ X : OrbitSurface Γ → ℝ, Good (3 / 32) (5 / 64) κ ∧ Good (5 / 32) (1 / 8) X ∧
      ∀ q ∈ tsupport κ, X q = 1 := by
  intro O Good
  have hCap : (5 / 32 : ℝ) < 2 * Real.sinh (1 / 4) := by
    linarith [Real.self_le_sinh_iff.mpr (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  obtain ⟨κ,hκ,hκSupp,hκSmooth,hκRead⟩ := exists_actual_signed_unit_cusp_outer_green_cutoff Γ c
    (3 / 32) (5 / 64) (by norm_num) (by norm_num) ((by norm_num : (3 / 32 : ℝ) < 5 / 32).trans hCap)
  obtain ⟨X,hX,hXSupp,hXSmooth,hXRead⟩ := exists_actual_signed_unit_cusp_outer_green_cutoff Γ c
    (5 / 32) (1 / 8) (by norm_num) (by norm_num) hCap
  obtain ⟨r,_,_,_,_,_,_,_,_,hRead⟩ := exists_actual_unit_cusp_radial_plateaus Γ c (1 / 4)
    (1 / 8) (1 / 16) (by norm_num) (by norm_num) (by norm_num) le_rfl
  let f (q : OrbitSurface Γ) := -1 / r q
  have hF (u : OrbitSurface Γ → ℝ) (a b : ℝ)
      (h : ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4),
        u (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff a b
          (-1 / ((classUnitFrame Γ c)⁻¹ • x).im)) :
      ∀ q ∈ O, u q = physicalEndExteriorCutoff a b (f q) := by
    intro q hq
    change q ∈ cuspClassRegionAt Γ (1 / 4) c at hq
    rw [cuspClassRegionAt_representative] at hq
    obtain ⟨x,hx,rfl⟩ := hq
    rw [h x hx]
    dsimp only [f]
    rw [hRead x hx]
  refine ⟨κ,X,⟨hκ,hκSupp,hκSmooth,hκRead⟩,⟨hX,hXSupp,hXSmooth,hXRead⟩,?_⟩
  exact actual_radial_cutoff_one_on_inner_support Γ O f _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) κ X hX hκSupp (hF κ _ _ hκRead) (hF X _ _ hXRead)

end WP.V5.Spectral.SchulzeExact

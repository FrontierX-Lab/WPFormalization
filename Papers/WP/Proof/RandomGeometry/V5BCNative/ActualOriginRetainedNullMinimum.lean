import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullContactFan

/-! Each actual distinct retained cusp has a null majorant with positive contacts.
Its coefficient is forced by the attained minimum of the original relative site squares. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 3800000 in
-- Normalize all small-height sites by the actual retained cusp period to use physical local finiteness.
/-- Every bounded sublevel of relative site squares at a distinct retained cusp consists
of finitely many squared lower-left values, modulo the actual primitive cusp period. -/
theorem actual_origin_relative_site_square_sublevel_finite (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (hDistinct : ∀ a : Γ, (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ≠ 0)
    (C : ℝ) (hC : 0 < C) :
    let N (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q
    {h : ℝ | ∃ a : Γ, h = (N a 1 0)^2 ∧ h ≤ C}.Finite := by
  classical
  intro N
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let u (a : Γ) := originKleinPole (M a)
  let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let v := kleinAction g Complex.I
  let W := originKleinBoundaryWeight Γ P
  let height (a : Γ) := (N a 1 0)^2
  let x (a : Γ) := -(N a 1 1 / N a 1 0)
  let T : Set ℝ := {h | ∃ a : Γ, h = height a ∧ h ≤ C}
  have hHeight (a : Γ) : 0 < height a := sq_pos_of_ne_zero (hDistinct a)
  have hCoeff : 0 < originKleinDecoration Q⁻¹ := originKleinDecoration_pos _
  let read (z : ℂ) := 2 * (1 - (v * star z).re) / (originKleinDecoration Q⁻¹ * W z)
  have hRead (a : Γ) : read (u a) = height a := by
    let r := 2 / (originKleinDecoration Q⁻¹ * height a)
    have hSite : W (u a) = r * (1 - (v * star (u a)).re) := by
      apply (actual_origin_null_support_site_relation Γ P Q p hp hP r a).2.mpr
      change 2 = (r * originKleinDecoration Q⁻¹) * height a
      dsimp only [r]
      field_simp [hCoeff.ne',(hHeight a).ne']
    have hWp : 0 < W (u a) := by
      change 0 < originKleinBoundaryWeight Γ P (originKleinPole (M a))
      rw [originKleinBoundaryWeight_at_site Γ P p hp hP a]
      exact originKleinDecoration_pos _
    apply (div_eq_iff (mul_pos hCoeff hWp).ne').mpr
    rw [hSite]
    dsimp only [r]
    field_simp [hCoeff.ne',(hHeight a).ne']
  have hD : Continuous (kleinActionDenom g) := by unfold kleinActionDenom; fun_prop
  have hSphere : (sphere (0 : ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨z₀,hz₀,hMax⟩ := (isCompact_sphere _ _).exists_isMaxOn hSphere hD.continuousOn
  let D₀ := kleinActionDenom g z₀
  have hD₀ : 0 < D₀ := kleinActionDenom_pos_closed g z₀
    (by simpa only [dist_zero_right] using (mem_sphere.mp hz₀).le)
  let ε := (2 * (1 / C)) / D₀
  have hε : 0 < ε := div_pos (mul_pos (by norm_num) (one_div_pos.mpr hC)) hD₀
  have hFinite := (actual_origin_boundary_weight_superlevel_finite Γ P p hp hP ε hε).image read
  have hSupport (a : Γ) (ha : height a ≤ C) (hx : x a ∈ Icc 0 1) : ε ≤ W (u a) := by
    have hX : N a 1 1 = -(x a) * N a 1 0 := by
      rw [show x a = _ from rfl,neg_neg,div_mul_cancel₀ _ (hDistinct a)]
    have hXsq : (x a)^2 ≤ (1 : ℝ)^2 := (sq_le_sq₀ hx.1 zero_le_one).mpr hx.2
    have hSum : (N a 1 0)^2 + (N a 1 1)^2 ≤ 2*C := by
      rw [hX]
      have h := mul_le_mul_of_nonneg_right hXsq (sq_nonneg (N a 1 0))
      change (N a 1 0)^2 ≤ C at ha
      nlinarith only [h,ha]
    have hPos : 0 < (N a 1 0)^2 + (N a 1 1)^2 :=
      add_pos_of_pos_of_nonneg (hHeight a) (sq_nonneg _)
    have hLower : 1/C ≤ originKleinDecoration (N a) := by
      rw [originKleinDecoration]
      have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) hPos hSum
      rwa [show 2 / (2*C) = 1/C by field_simp [hC.ne']] at h
    let k := originKleinPole (N a)
    have hk : ‖k‖ = 1 := originKleinPole_norm _
    have hDec := originKleinDecoration_precompose Q (N a)
    rw [show N a * Q⁻¹ = M a from mul_inv_cancel_right (M a) Q] at hDec
    change kleinActionDenom g k * originKleinDecoration (M a) = 2 * originKleinDecoration (N a)
      at hDec
    have hDk : kleinActionDenom g k ≤ D₀ := hMax (mem_sphere.mpr (by rw [dist_zero_right,hk]))
    change ε ≤ originKleinBoundaryWeight Γ P (originKleinPole (M a))
    rw [originKleinBoundaryWeight_at_site Γ P p hp hP a]
    apply (div_le_iff₀ hD₀).mpr
    calc
      2 * (1 / C) ≤ 2 * originKleinDecoration (N a) :=
        mul_le_mul_of_nonneg_left hLower (by norm_num)
      _ = kleinActionDenom g k * originKleinDecoration (M a) := hDec.symm
      _ ≤ D₀ * originKleinDecoration (M a) :=
        mul_le_mul_of_nonneg_right hDk (originKleinDecoration_pos _).le
      _ = _ := mul_comm _ _
  have hT : T.Finite := hFinite.subset (by
    rintro t ⟨a,rfl,ha⟩
    let m : ℤ := -⌊x a⌋
    let b := f ^ m * a
    obtain ⟨hbHeight,hbX⟩ :=
      actual_origin_relative_site_integer_translate Γ P Q a f hQ m (hDistinct a)
    have hSame : height b = height a := hbHeight
    have hxB : x b = x a - (⌊x a⌋ : ℝ) := by
      change x b = x a + (m : ℝ) at hbX
      simpa only [m,Int.cast_neg,sub_eq_add_neg] using hbX
    have h0 : 0 ≤ x b := by rw [hxB]; exact sub_nonneg.mpr (Int.floor_le _)
    have h1 : x b ≤ 1 := by rw [hxB]; linarith only [Int.lt_floor_add_one (x a)]
    exact ⟨u b,hSupport b (hSame.trans_le ha) ⟨h0,h1⟩,(hRead b).trans hSame⟩)
  exact hT

/-- The positive relative lower-left square has a genuine minimum on the original orbit
of a distinct retained cusp, with the primitive period and original decoration preserved. -/
theorem actual_origin_relative_site_square_minimum (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (hDistinct : ∀ a : Γ, (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ≠ 0) :
    let N (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q
    ∃ a : Γ, ∀ b : Γ, (N a 1 0)^2 ≤ (N b 1 0)^2 := by
  classical
  intro N
  let height (a : Γ) := (N a 1 0)^2
  let C := height 1
  let T : Set ℝ := {h | ∃ a : Γ, h = height a ∧ h ≤ C}
  have hC : 0 < C := sq_pos_of_ne_zero (hDistinct 1)
  have hT : T.Finite :=
    actual_origin_relative_site_square_sublevel_finite Γ P Q p f hp hP hQ hDistinct C hC
  have hNe : T.Nonempty := ⟨C,1,rfl,le_rfl⟩
  obtain ⟨m,hm,hMin⟩ := Set.exists_min_image T id hT hNe
  obtain ⟨a,ha,haC⟩ := hm
  refine ⟨a,fun b => ?_⟩
  change height a ≤ height b
  by_cases hb : height b ≤ C
  · exact ha ▸ hMin (height b) ⟨b,rfl,hb⟩
  · exact (ha ▸ haC).trans (le_of_not_ge hb)

set_option maxHeartbeats 2050000 in
-- The attained relative minimum forces both the exact support and its genuine positive site.
/-- Every distinct retained cusp has an actual positive-coefficient null majorant of the full
original decoration, with an original positive contact. -/
theorem actual_retained_cusp_origin_null_support_exists (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (hDistinct : ∀ a : Γ, (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) 1 0 ≠ 0) :
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    ∃ r : ℝ, 0 < r ∧
      (∀ u : ℂ, ‖u‖ = 1 → originKleinBoundaryWeight Γ P u ≤ r * (1 - (v * star u).re)) ∧
      (actualOriginNullContactAbscissas Γ P Q r).Nonempty := by
  intro v
  obtain ⟨a,hMin⟩ := actual_origin_relative_site_square_minimum Γ P Q p f hp hP hQ hDistinct
  let M (b : Γ) := P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ))
  let N (b : Γ) := M b * Q
  let d := originKleinDecoration Q⁻¹
  let r := 2 / (d * (N a 1 0)^2)
  have hd : 0 < d := originKleinDecoration_pos _
  have ha : 0 < (N a 1 0)^2 := sq_pos_of_ne_zero (hDistinct a)
  have hr : 0 < r := div_pos (by norm_num) (mul_pos hd ha)
  have hR : 2 = (r*d)*(N a 1 0)^2 := by
    dsimp only [r]
    rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hd.ne' ha.ne')]
  have hSite := (actual_origin_null_support_site_relation Γ P Q p hp hP r a).2.mpr hR
  refine ⟨r,hr,?_,⟨-(N a 1 1 / N a 1 0),a,hSite,rfl⟩⟩
  intro u hu
  by_cases hU : ∃ b : Γ, originKleinPole (M b) = u
  · obtain ⟨b,rfl⟩ := hU
    apply (actual_origin_null_support_site_relation Γ P Q p hp hP r b).1.mpr
    rw [hR]
    exact mul_le_mul_of_nonneg_left (hMin b) (mul_pos hr hd).le
  · rw [originKleinBoundaryWeight_off_sites Γ P u (fun b hb => hU ⟨b,hb⟩)]
    apply mul_nonneg hr.le
    have hv : ‖v‖ = 1 := (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
    have h : ‖v * star u‖ = 1 := by rw [norm_mul,Complex.star_def,Complex.norm_conj,hv,hu,mul_one]
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq h)

/-- The coefficient of a genuine null support with a positive original contact is forced. -/
theorem actual_origin_null_support_coefficient_unique (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r s : ℝ) :
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    let W := originKleinBoundaryWeight Γ P
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ s * (1 - (v * star u).re)) →
    (actualOriginNullContactAbscissas Γ P Q r).Nonempty →
    (actualOriginNullContactAbscissas Γ P Q s).Nonempty → r = s := by
  intro v W hR hS hNeR hNeS
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  have hLe (r' s' : ℝ) (h : (actualOriginNullContactAbscissas Γ P Q r').Nonempty)
      (hMaj : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ s' * (1 - (v * star u).re)) : r' ≤ s' := by
    obtain ⟨x,a,hC,_⟩ := h
    let u := originKleinPole (M a)
    have hu : ‖u‖ = 1 := originKleinPole_norm _
    have hWP : 0 < W u := by
      change 0 < originKleinBoundaryWeight Γ P (originKleinPole (M a))
      rw [originKleinBoundaryWeight_at_site Γ P p hp hP a]
      exact originKleinDecoration_pos _
    let d := 1 - (v * star u).re
    have hv : ‖v‖ = 1 := (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
    have hn : ‖v * star u‖ = 1 := by rw [norm_mul,Complex.star_def,Complex.norm_conj,hv,hu,mul_one]
    have hD : 0 ≤ d := sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq hn)
    have hC' : W u = r' * d := hC
    have hDPos : 0 < d := by
      apply lt_of_le_of_ne hD
      intro he
      rw [←he,mul_zero] at hC'
      exact hWP.ne' hC'
    exact (mul_le_mul_iff_of_pos_right hDPos).mp (hC'.symm.le.trans (hMaj u hu))
  exact (hLe r s hNeR hS).antisymm (hLe s r hNeS hR)

end WP.V5.Brownian.BC

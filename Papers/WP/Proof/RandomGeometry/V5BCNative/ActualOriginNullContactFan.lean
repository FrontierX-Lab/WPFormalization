import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCofiniteNullSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedCornerOrder
import Papers.WP.Proof.Geometry.ParabolicPowerFrame

/-! The physical null face uses a discrete periodic set of original
origin contacts in the true frame of its retained cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- Actual finite ideal abscissas of the positive origin contacts of
a physical null support, in its own fixed retained cusp frame. -/
def actualOriginNullContactAbscissas (Γ : Subgroup SL(2, ℝ)) (P Q : SL(2, ℝ)) (r : ℝ) : Set ℝ :=
  {x | ∃ a : Γ,
    let M := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    let N := M * Q
    let u := originKleinPole M
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    originKleinBoundaryWeight Γ P u = r * (1 - (v * star u).re) ∧
      x = -(N 1 1 / N 1 0)}

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem null_contact_abscissa_change (N : SL(2, ℝ)) (t : ℝ) (hN : N 1 0 ≠ 0)
    (A : SL(2, ℝ)) (hA : A = unipotent t ∨ A = -unipotent t) :
    ((N * A) 1 0)^2 = (N 1 0)^2 ∧
      -((N * A) 1 1 / (N * A) 1 0) = -(N 1 1 / N 1 0) - t := by
  rcases hA with rfl | rfl
  · simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,unipotent]
    norm_num
    field_simp [hN]
    ring
  · simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,unipotent]
    norm_num
    field_simp [hN]
    ring

set_option maxHeartbeats 1300000 in
-- The integer shift is the exact original deck action on the retained cusp frame.
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Applying an actual primitive cusp power translates the relative abscissa and fixes the
squared lower-left entry, for every original site away from that cusp. -/
theorem actual_origin_relative_site_integer_translate (P Q : SL(2, ℝ)) (a f : Γ)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) (n : ℤ) :
    let N (c : Γ) := P⁻¹ * ((c⁻¹ : Γ) : SL(2, ℝ)) * Q
    let b := f ^ n * a
    N a 1 0 ≠ 0 →
    (N b 1 0)^2 = (N a 1 0)^2 ∧
      -(N b 1 1 / N b 1 0) = -(N a 1 1 / N a 1 0) + (n : ℝ) := by
  intro N b hNZ
  let A := inFrame Q (((f ^ (-n) : Γ) : SL(2, ℝ)))
  have hN : N b = N a * A := by
    simp only [N,b,A,inFrame,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_zpow,
      mul_inv_rev,zpow_neg]
    group
  have hA : A = unipotent (-(n : ℝ)) ∨ A = -unipotent (-(n : ℝ)) := by
    simpa only [A,Subgroup.coe_zpow,Int.cast_neg,mul_one] using
      signed_inFrame_zpow_in_cusp_frame Q (f : SL(2, ℝ)) 1 one_ne_zero hQ (-n)
  rw [hN]
  simpa only [sub_neg_eq_add] using
    null_contact_abscissa_change (N a) (-(n : ℝ)) hNZ A hA

/-- The original positive null contacts are periodic under the true
width-one primitive action of the retained cusp. -/
theorem actual_origin_null_contact_abscissas_periodic (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (x : ℝ) (hx : x ∈ actualOriginNullContactAbscissas Γ P Q r) (n : ℤ) :
    x + (n : ℝ) ∈ actualOriginNullContactAbscissas Γ P Q r := by
  obtain ⟨a,hSite,hx⟩ := hx
  let N (c : Γ) := P⁻¹ * ((c⁻¹ : Γ) : SL(2, ℝ)) * Q
  let b := f ^ n * a
  have hValue := (actual_origin_null_support_site_relation Γ P Q p hp hP r a).2.mp hSite
  change 2 = (r * originKleinDecoration Q⁻¹) * (N a 1 0)^2 at hValue
  have hNZ : N a 1 0 ≠ 0 := by
    intro he
    simp [he] at hValue
  obtain ⟨hSquare,hShift⟩ := actual_origin_relative_site_integer_translate Γ P Q a f hQ n hNZ
  refine ⟨b,?_,?_⟩
  · apply (actual_origin_null_support_site_relation Γ P Q p hp hP r b).2.mpr
    change 2 = (r * originKleinDecoration Q⁻¹) * (N b 1 0)^2
    rw [show (N b 1 0)^2 = (N a 1 0)^2 from hSquare]
    exact hValue
  · change x + (n : ℝ) = -(N b 1 1 / N b 1 0)
    rw [show -(N b 1 1 / N b 1 0) = -(N a 1 1 / N a 1 0) + (n : ℝ) from hShift,hx]

set_option maxHeartbeats 1900000 in
-- Contact equality gives a uniform positive boundary weight on each finite normalized interval.
/-- The actual original positive contacts for a null support are
locally finite in their physical retained cusp frame. -/
theorem actual_origin_null_contact_abscissas_finite_on_interval (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r : ℝ) (hr : 0 < r) (l t : ℝ) :
    (actualOriginNullContactAbscissas Γ P Q r ∩ Icc l t).Finite := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let J := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q⁻¹)
  let f (u : ℂ) := (J u).re / (1 - (J u).im)
  let a₀ := r * originKleinDecoration Q⁻¹
  have ha₀ : 0 < a₀ := mul_pos hr (originKleinDecoration_pos _)
  let L := max |l| |t|
  have hL : 0 ≤ L := (abs_nonneg l).trans (le_max_left _ _)
  let ε := a₀ / (1 + L ^ 2)
  have hε : 0 < ε := div_pos ha₀ (by positivity)
  have hD : Continuous (kleinActionDenom g) := by unfold kleinActionDenom; fun_prop
  have hS : (sphere (0 : ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨u₀,hu₀,hTop⟩ := (isCompact_sphere _ _).exists_isMaxOn hS hD.continuousOn
  let D₀ := kleinActionDenom g u₀
  have hD₀ : 0 < D₀ := kleinActionDenom_pos_closed g u₀
    (by simpa only [dist_zero_right] using (mem_sphere.mp hu₀).le)
  let δ := 2 * ε / D₀
  have hδ : 0 < δ := div_pos (mul_pos (by norm_num) hε) hD₀
  have hF := (actual_origin_boundary_weight_superlevel_finite Γ P p hp hP δ hδ).image f
  apply hF.subset
  intro x hx
  obtain ⟨e,hSite,hxE⟩ := hx.1
  let M := P⁻¹ * ((e⁻¹ : Γ) : SL(2, ℝ))
  let N := M * Q
  let v := originKleinPole N
  let u := originKleinPole M
  have hv : ‖v‖ = 1 := originKleinPole_norm N
  have hC := (actual_origin_null_support_site_relation Γ P Q p hp hP r e).2.mp hSite
  change 2 = a₀ * (N 1 0)^2 at hC
  have hCne : N 1 0 ≠ 0 := by intro h; simp [h] at hC
  change x = -(N 1 1 / N 1 0) at hxE
  have hX : N 1 1 = -x * N 1 0 := by rw [hxE,neg_neg,div_mul_cancel₀ _ hCne]
  have hXb : -L ≤ x ∧ x ≤ L := by
    refine ⟨?_,?_⟩
    · exact (neg_le_neg (le_max_left |l| |t|)).trans ((neg_abs_le l).trans hx.2.1)
    · exact hx.2.2.trans ((le_abs_self t).trans (le_max_right |l| |t|))
  have hXS : x ^ 2 ≤ L ^ 2 := by
    have hAbs := abs_le.mpr hXb
    have h := (sq_le_sq₀ (abs_nonneg x) hL).mpr hAbs
    rwa [sq_abs] at h
  have hDec : originKleinDecoration N = a₀ / (1 + x ^ 2) := by
    rw [originKleinDecoration,hX]
    have he : (N 1 0)^2 + (-x * N 1 0)^2 = (N 1 0)^2 * (1 + x ^ 2) := by ring
    rw [he,hC]
    field_simp [hCne,show 1 + x ^ 2 ≠ 0 by positivity]
  have hLower : ε ≤ originKleinDecoration N := by
    rw [hDec]
    exact div_le_div_of_nonneg_left ha₀.le (by positivity) (by linarith only [hXS])
  have hMaj := originKleinDecoration_precompose Q N
  have hFrame : N * Q⁻¹ = M := mul_inv_cancel_right M Q
  rw [hFrame] at hMaj
  change kleinActionDenom g v * originKleinDecoration M = 2 * originKleinDecoration N at hMaj
  have hUpper : kleinActionDenom g v ≤ D₀ := hTop (mem_sphere.mpr (by rw [dist_zero_right,hv]))
  have hMul := (mul_le_mul_of_nonneg_left hLower (by norm_num : (0 : ℝ) ≤ 2)).trans_eq hMaj.symm
  have hPos := (originKleinDecoration_pos M).le
  have hSiteWeight : δ ≤ originKleinBoundaryWeight Γ P u := by
    change δ ≤ originKleinBoundaryWeight Γ P (originKleinPole M)
    rw [originKleinBoundaryWeight_at_site Γ P p hp hP e]
    apply (div_le_iff₀ hD₀).mpr
    exact hMul.trans ((mul_le_mul_of_nonneg_right hUpper hPos).trans_eq (mul_comm _ _))
  have hPole : J u = v := by
    have he := originKleinPole_precompose Q⁻¹ M
    rw [inv_inv] at he
    exact he.symm
  refine ⟨u,hSiteWeight,?_⟩
  change (J u).re / (1 - (J u).im) = x
  rw [hPole,originPole_abscissa_of_lower_ne N hCne]
  exact hxE.symm

/-- Two unit ideal poles coincide when their null support pairing vanishes. -/
theorem actual_null_ideal_eq_of_zero (v u : ℂ) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (h : 1 - (v * star u).re = 0) : u = v := by
  have hSquares (z : ℂ) (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hZ := congrArg (fun a : ℝ => a ^ 2) hz
    rw [Complex.sq_norm,Complex.normSq_apply] at hZ
    simpa only [pow_two,one_mul] using hZ
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h
  have hDist : (u.re - v.re)^2 + (u.im - v.im)^2 = 0 := by
    nlinarith only [hSquares u hu,hSquares v hv,h]
  exact Complex.ext (by nlinarith only [hDist,sq_nonneg (u.im - v.im)])
    (by nlinarith only [hDist,sq_nonneg (u.re - v.re)])

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A null supporting face containing a finite point has at least one
positive original contact in its actual cusp frame. -/
theorem actual_origin_null_contact_abscissas_nonempty_of_hull
    (P Q : SL(2, ℝ)) (r : ℝ) (hr : 0 < r) (q : ℂ) (hq : ‖q‖ < 1) :
    let W := originKleinBoundaryWeight Γ P
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    let X (u : ℂ) := r * (1 - (v * star u).re)
    q ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} →
    (actualOriginNullContactAbscissas Γ P Q r).Nonempty := by
  intro W v X hHull
  by_contra hNo
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  have hv : ‖v‖ = 1 := (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hSub : C ⊆ {v} := by
    rintro u ⟨hu,hU⟩
    by_cases hSite : ∃ a : Γ, originKleinPole (M a) = u
    · obtain ⟨a,rfl⟩ := hSite
      let N := M a * Q
      exact (hNo ⟨-(N 1 1 / N 1 0),a,hU,rfl⟩).elim
    · change originKleinBoundaryWeight Γ P u = X u at hU
      rw [originKleinBoundaryWeight_off_sites Γ P u (fun a ha => hSite ⟨a,ha⟩)] at hU
      have hE : 1 - (v * star u).re = 0 :=
        (mul_eq_zero.mp hU.symm).resolve_left hr.ne'
      exact actual_null_ideal_eq_of_zero v u hv hu hE
  have he := (convexHull_mono hSub) hHull
  rw [convexHull_singleton] at he
  exact (ne_of_lt hq) ((show q = v from he) ▸ hv)

set_option maxHeartbeats 1500000 in
-- Finite interval extrema give the exact adjacent contacts, including points already on a site.
/-- On every true width-one null fan, a finite horizontal coordinate
is bracketed by consecutive original positive contact abscissas. -/
theorem actual_origin_null_contact_has_consecutive_pair (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hr : 0 < r) (x : ℝ)
    (hNe : (actualOriginNullContactAbscissas Γ P Q r).Nonempty) :
    let C := actualOriginNullContactAbscissas Γ P Q r
    ∃ (a b : ℝ), a ∈ C ∧ b ∈ C ∧ a ≤ x ∧ x < b ∧
      ∀ c ∈ C, ¬ (a < c ∧ c < b) := by
  classical
  intro C
  obtain ⟨y,hy⟩ := hNe
  obtain ⟨m,hm⟩ := exists_int_lt (x - y)
  obtain ⟨n,hn⟩ := exists_int_gt (x - y)
  let l := y + (m : ℝ)
  let t := y + (n : ℝ)
  have hl : l ∈ C := actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r y hy m
  have ht : t ∈ C := actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r y hy n
  have hlx : l ≤ x := by dsimp only [l]; linarith only [hm]
  have hxt : x < t := by dsimp only [t]; linarith only [hn]
  let L := C ∩ Icc l x
  let R := C ∩ Ioc x t
  have hL : L.Finite :=
    actual_origin_null_contact_abscissas_finite_on_interval Γ P Q p hp hP r hr l x
  have hR' := actual_origin_null_contact_abscissas_finite_on_interval Γ P Q p hp hP r hr x t
  have hR : R.Finite := hR'.subset (fun z hz => ⟨hz.1,hz.2.1.le,hz.2.2⟩)
  have hLne : hL.toFinset.Nonempty := ⟨l,hL.mem_toFinset.mpr ⟨hl,le_rfl,hlx⟩⟩
  have hRne : hR.toFinset.Nonempty := ⟨t,hR.mem_toFinset.mpr ⟨ht,hxt,le_rfl⟩⟩
  let a := hL.toFinset.max' hLne
  let b := hR.toFinset.min' hRne
  have ha : a ∈ L := hL.mem_toFinset.mp (Finset.max'_mem _ _)
  have hb : b ∈ R := hR.mem_toFinset.mp (Finset.min'_mem _ _)
  refine ⟨a,b,ha.1,hb.1,ha.2.2,hb.2.1,?_⟩
  intro u hu h
  by_cases hUx : u ≤ x
  · have huL : u ∈ L := ⟨hu,ha.2.1.trans h.1.le,hUx⟩
    exact h.1.not_ge (Finset.le_max' _ _ (hL.mem_toFinset.mpr huL))
  · have huR : u ∈ R := ⟨hu,lt_of_not_ge hUx,h.2.le.trans hb.2.2⟩
    exact h.2.not_ge (Finset.min'_le _ _ (hR.mem_toFinset.mpr huR))

end WP.V5.Brownian.BC

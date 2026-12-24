import Papers.WP.Proof.Geometry.SemiIdealGeodesics
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses
import Papers.WP.Proof.Geometry.ParabolicNormalizer
import Papers.WP.Proof.Geometry.HorizontalDeckPowers
import Papers.WP.Proof.Geometry.PowerAxisRange
import Papers.WP.Proof.Geometry.ParabolicFrame
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel

/-! A genuine simple waist avoids the closed length-one cusp tails. The
semicircle intersection with a unit translate gives the stronger height
bound of one half. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicCollar

private theorem mem_conjugateAxis_iff (P : SL(2, ℝ)) (z : ℍ) :
    z ∈ range (conjugateAxis P) ↔ (P⁻¹ • z).re = 0 := by
  rw [← WP.Geometry.HyperbolicModel.Axial.Uniqueness.mem_range_axis_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, by simp [conjugateAxis]⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, by simpa [conjugateAxis] using congrArg (fun z : ℍ => P • z) hr⟩

private theorem real_mobius_denom_ne_zero (A : SL(2, ℝ)) (z : ℍ) :
    (A 1 0 * z.re + A 1 1) ^ 2 + (A 1 0 * z.im) ^ 2 ≠ 0 := by
  by_cases h : A 1 0 = 0
  · have hd : A 1 1 ≠ 0 := by
      intro hz
      have he := A.property
      rw [Matrix.det_fin_two, h, hz, mul_zero, mul_zero, sub_zero] at he
      norm_num at he
    simpa only [h, zero_mul, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      using pow_ne_zero 2 hd
  · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero h z.im_pos.ne'))).ne'

private theorem conjugateAxis_vertical_or_circle (P : SL(2, ℝ)) :
    (∃ c : ℝ, range (conjugateAxis P) = {z : ℍ | z.re = c}) ∨
      ∃ c R : ℝ, range (conjugateAxis P) = {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R} := by
  let M := P⁻¹
  let A := M 0 0 * M 1 0
  let B := M 0 0 * M 1 1 + M 0 1 * M 1 0
  let C := M 0 1 * M 1 1
  have hPoly (z : ℍ) : z ∈ range (conjugateAxis P) ↔
      A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C = 0 := by
    rw [mem_conjugateAxis_iff, specialLinear_smul_re, div_eq_zero_iff]
    simp only [real_mobius_denom_ne_zero, or_false]
    have h : (M 0 0 * z.re + M 0 1) * (M 1 0 * z.re + M 1 1) + A * z.im ^ 2 =
        A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C := by
      dsimp only [A, B, C]
      ring
    rw [h]
  by_cases hA : A = 0
  · left
    have hD : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using M.property
    have hB : B ≠ 0 := by
      intro hB
      dsimp only [B] at hB
      have h1 : M 0 0 * M 1 1 = 1 / 2 := by linarith
      have h2 : M 0 1 * M 1 0 = -(1 / 2) := by linarith
      rcases mul_eq_zero.mp hA with h | h
      · rw [h, zero_mul] at h1
        norm_num at h1
      · rw [h, mul_zero] at h2
        norm_num at h2
    refine ⟨-C / B, ?_⟩
    ext z
    rw [hPoly, hA, zero_mul, zero_add]
    change (_ = 0) ↔ z.re = -C / B
    rw [eq_div_iff hB]
    constructor <;> intro h <;> linarith
  · right
    let c := -B / (2 * A)
    let z₀ := conjugateAxis P 0
    let R := (z₀.re - c) ^ 2 + z₀.im ^ 2
    have hc : 2 * A * c = -B := by dsimp only [c]; field_simp
    have h₀ := (hPoly z₀).mp (mem_range_self 0)
    refine ⟨c, R, ?_⟩
    ext z
    rw [hPoly]
    change (_ = 0) ↔ (z.re - c) ^ 2 + z.im ^ 2 = R
    have he : A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C =
        A * (((z.re - c) ^ 2 + z.im ^ 2) - R) := by
      dsimp only [R]
      linear_combination h₀ + (z.re - z₀.re) * hc
    rw [he, mul_eq_zero, or_iff_right hA, sub_eq_zero]

private theorem signed_unit_square (b : SL(2, ℝ))
    (hb : b = unipotent 1 ∨ b = -unipotent 1) : b * b = unipotent 2 := by
  rcases hb with h | h
  all_goals rw [h]
  all_goals try rw [neg_mul_neg]
  all_goals apply Subtype.ext
  all_goals change (unipotent 1).val * (unipotent 1).val = (unipotent 2).val
  all_goals ext i j
  all_goals fin_cases i <;> fin_cases j <;> norm_num [unipotent, Matrix.mul_apply, Fin.sum_univ_two]

private theorem lower_left_zero_of_vertical_axis (a : SL(2, ℝ))
    (ha : 2 < |Matrix.trace a.val|) (c : ℝ)
    (hVert : range (hyperbolicAxis a ha) = {z : ℍ | z.re = c}) : a 1 0 = 0 := by
  let U := unipotent c
  let A := inFrame U a
  have hU (t : ℝ) : U • axis t ∈ range (hyperbolicAxis a ha) := by
    rw [hVert]
    change (unipotent c • axis t).re = c
    rw [unipotent_smul, UpperHalfPlane.vadd_re, (WP.Geometry.HyperbolicModel.Axial.Uniqueness.mem_range_axis_iff _).mp (mem_range_self t), add_zero]
  have hAAxis (t : ℝ) : A • axis t ∈ range axis := by
    have hMoved : a • (U • axis t) ∈ range (hyperbolicAxis a ha) := by
      obtain ⟨s, hs⟩ := hU t
      rw [← hs, hyperbolicAxis_translates]
      exact mem_range_self _
    rw [hVert] at hMoved
    change (a • (U • axis t)).re = c at hMoved
    rw [WP.Geometry.HyperbolicModel.Axial.Uniqueness.mem_range_axis_iff]
    change (((U⁻¹ * a * U) : SL(2, ℝ)) • axis t).re = 0
    rw [mul_smul, mul_smul, inv_horizontal_action U c (unipotent_smul c), UpperHalfPlane.vadd_re, hMoved]
    ring
  have hDiam := WP.Geometry.HyperbolicModel.ConvexDomain.diameter_of_axis_range A hAAxis
  have hTrace : 2 < |Matrix.trace A.val| := by
    change 2 < |Matrix.trace (inFrame U a).val|
    rwa [trace_inFrame]
  have hL : A 1 0 = 0 := by
    rcases diagonal_or_antidiagonal_of_diameter A hDiam with h | h
    · exact h.2
    · rw [Matrix.trace_fin_two, h.1, h.2, zero_add, abs_zero] at hTrace
      linarith
  change (Matrix.adjugate U.val * a.val * U.val) 1 0 = 0 at hL
  simpa [U, unipotent, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hL

/-- A hyperbolic axis which does not meet its translate by the actual
unit parabolic stays below height one half in the cusp frame. -/
theorem height_le_half_of_unit_parabolic_axis_disjoint
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (a b : Γ)
    (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|)
    (hb : (b : SL(2, ℝ)) = unipotent 1 ∨ (b : SL(2, ℝ)) = -unipotent 1)
    (hDis : Disjoint (range (hyperbolicAxis a ha))
      ((fun z : ℍ => (b : SL(2, ℝ)) • z) '' range (hyperbolicAxis a ha)))
    (z : ℍ) (hz : z ∈ range (hyperbolicAxis a ha)) : z.im ≤ 1 / 2 := by
  rcases conjugateAxis_vertical_or_circle (conjugator a ha) with ⟨c, hVert⟩ | ⟨c, R, hCircle⟩
  · have hUpper := lower_left_zero_of_vertical_axis a ha c hVert
    have hSq : unipotent 2 ∈ Γ := signed_unit_square b hb ▸ Γ.mul_mem b.property b.property
    have hTwo := unipotent_zero_of_upper_hyperbolic Γ a a.property hUpper ha 2 hSq
    norm_num at hTwo
  · by_contra! hHigh
    change range (hyperbolicAxis a ha) = _ at hCircle
    have hzR : (z.re - c) ^ 2 + z.im ^ 2 = R := by
      rwa [hCircle] at hz
    have hPos : 0 < R - 1 / 4 := by nlinarith [sq_nonneg (z.re - c)]
    let y := Real.sqrt (R - 1 / 4)
    let u : ℍ := ⟨⟨c - 1 / 2, y⟩, Real.sqrt_pos.mpr hPos⟩
    let v : ℍ := ⟨⟨c + 1 / 2, y⟩, Real.sqrt_pos.mpr hPos⟩
    have hSq : y ^ 2 = R - 1 / 4 := Real.sq_sqrt hPos.le
    have hU : u ∈ range (hyperbolicAxis a ha) := by
      rw [hCircle]
      change (c - 1 / 2 - c) ^ 2 + y ^ 2 = R
      rw [hSq]
      ring
    have hV : v ∈ range (hyperbolicAxis a ha) := by
      rw [hCircle]
      change (c + 1 / 2 - c) ^ 2 + y ^ 2 = R
      rw [hSq]
      ring
    have hUV : (b : SL(2, ℝ)) • u = v := by
      rw [signed_unipotent_action b 1 hb]
      apply UpperHalfPlane.ext_re_im
      · rw [UpperHalfPlane.vadd_re]
        change 1 + (c - 1 / 2) = c + 1 / 2
        ring
      · exact UpperHalfPlane.vadd_im _ _
    exact Set.disjoint_left.mp hDis hV ⟨u, hU, hUV⟩

/-- Conjugation into the actual unit-cusp frame preserves the avoidance
bound on the original hyperbolic axis. -/
theorem height_le_half_of_unit_parabolic_axis_disjoint_inFrame
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (a b : Γ)
    (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|) (P : SL(2, ℝ))
    (hb : inFrame P b = unipotent 1 ∨ inFrame P b = -unipotent 1)
    (hDis : Disjoint (range (hyperbolicAxis a ha))
      ((fun z : ℍ => (b : SL(2, ℝ)) • z) '' range (hyperbolicAxis a ha)))
    (z : ℍ) (hz : z ∈ range (hyperbolicAxis a ha)) : (P⁻¹ • z).im ≤ 1 / 2 := by
  let Γ' := conjugatedGroup Γ P
  let : DiscreteTopology Γ' := conjugatedGroup_discrete Γ P
  let a' := toFrameEquiv Γ P a
  let b' := toFrameEquiv Γ P b
  have ha' : 2 < |Matrix.trace (a' : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace (inFrame P a).val|
    rwa [trace_inFrame]
  have hRange : range (hyperbolicAxis a' ha') =
      range (fun r : ℝ => P⁻¹ • hyperbolicAxis a ha r) := by
    change range (hyperbolicAxis (P⁻¹ * (a : SL(2, ℝ)) * P) ha') = _
    have hConj : 2 < |Matrix.trace (P⁻¹ * (a : SL(2, ℝ)) * (P⁻¹)⁻¹).val| := by
      rwa [trace_conjugate]
    have hDep (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
        (he : A = P⁻¹ * (a : SL(2, ℝ)) * P) :
        range (hyperbolicAxis A hA) =
          range (hyperbolicAxis (P⁻¹ * (a : SL(2, ℝ)) * P) ha') := by
      subst A
      rfl
    exact (hDep _ hConj (by rw [inv_inv])).symm.trans
      (range_hyperbolicAxis_conjugate (a : SL(2, ℝ)) P⁻¹ ha hConj)
  apply height_le_half_of_unit_parabolic_axis_disjoint Γ' a' b' ha' hb
  · rw [hRange]
    apply Set.disjoint_left.mpr
    rintro w ⟨r, rfl⟩ ⟨_, ⟨s, rfl⟩, he⟩
    have he' : (b : SL(2, ℝ)) • hyperbolicAxis a ha s = hyperbolicAxis a ha r := by
      have h := congrArg (fun x : ℍ => P • x) he
      change P • (inFrame P b • (P⁻¹ • hyperbolicAxis a ha s)) = _ at h
      simpa only [inFrame, mul_smul, smul_inv_smul] using h
    exact Set.disjoint_left.mp hDis (mem_range_self r) ⟨_, mem_range_self s, he'⟩
  · rw [hRange]
    obtain ⟨r, rfl⟩ := hz
    exact mem_range_self r

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.AxisIntersection
open WP.V5.Local.WordGraphBorel
open WP.V5.Stage1 WP.V5.Local.Factorial WP.V5.Local.WindowGroup

/-- A true primitive simple PSL waist avoids the length-one tail of every
actual ambient unit parabolic, in the same coherent frame. -/
theorem simple_waist_height_le_half_inFrame
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (a b : l.group)
    (hA : IsAxial (l.equivalence a : PSL2))
    (hSimple : hasSimpleWaistTrace Γ (l.equivalence a : PSL2))
    (P : SL(2, ℝ)) (hb : inFrame P b = unipotent 1 ∨ inFrame P b = -unipotent 1)
    (z : ℍ) (hz : z ∈ axisSet (l.equivalence a : PSL2)) : (P⁻¹ • z).im ≤ 1 / 2 := by
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  have ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val| := by
    rw [← l.projects a] at hA
    exact (isAxial_mk_iff _).mp hA
  let f := hyperbolicAxis a ha
  let L := translationLength (a : SL(2, ℝ))
  have hf : Isometry f := isometry_hyperbolicAxis _ _
  have hL : 0 < L := translationLength_pos _ ha
  have ht (r : ℝ) : (l.equivalence a : PSL2) • f r = f (r + L) := by
    rw [CoherentLift.lift_action]
    exact hyperbolicAxis_translates _ _ _
  have hRange : axisSet (l.equivalence a : PSL2) = range f :=
    axisSet_eq_range _ _ hf _ hL ht
  have hImage : (fun x : ℍ => (l.equivalence b : PSL2) • x) '' range f =
      axisSet ((l.equivalence b : PSL2) * (l.equivalence a : PSL2) * (l.equivalence b : PSL2)⁻¹) := by
    let g := fun r : ℝ => (l.equivalence b : PSL2) • f r
    rw [axisSet_eq_range _ g ((isometry_smul ℍ (l.equivalence b : PSL2)).comp hf) L hL
      (fun r => by simp only [g, mul_smul, inv_smul_smul, ht])]
    exact (range_comp (fun x : ℍ => (l.equivalence b : PSL2) • x) f).symm
  apply height_le_half_of_unit_parabolic_axis_disjoint_inFrame l.group a b ha P hb
  · apply Set.disjoint_left.mpr
    intro w hw hw'
    have hwAxis : w ∈ axisSet (l.equivalence a : PSL2) := hRange.symm ▸ hw
    have hwOther : w ∈ axisSet ((l.equivalence b : PSL2) * (l.equivalence a : PSL2) *
        (l.equivalence b : PSL2)⁻¹) := by
      rw [← hImage]
      simpa only [CoherentLift.lift_action] using hw'
    obtain ⟨n, hn⟩ := hSimple _ (l.equivalence b).property ⟨w, hwAxis, hwOther⟩
    have hab : b = a ^ n := by
      apply l.equivalence.injective
      rw [map_zpow]
      exact Subtype.ext hn
    have hComm : Commute (inFrame P b) (inFrame P a) := by
      have h := ((Commute.refl a).zpow_left n).map l.group.subtype
      rw [← hab] at h
      simpa only [MulAut.conj_apply, inv_inv, Subgroup.subtype_apply, inFrame] using
        h.map (MulAut.conj P⁻¹)
    obtain ⟨q, hq⟩ := signed_unipotent_of_commute_signed _ _ 1 one_ne_zero hb hComm
    have ha' := signed_unipotent_abs_trace _ _ hq
    rw [trace_inFrame] at ha'
    exact (ne_of_gt ha) ha'
  · exact hRange ▸ hz

/-- The same height estimate holds for every actual lift of the given
simple waist. Changing the cusp frame conjugates the same parabolic. -/
theorem lifted_simple_waist_height_le_half_inFrame
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (a b : l.group)
    (ha : IsAxial (l.equivalence a : PSL2))
    (hSimple : hasSimpleWaistTrace Γ (l.equivalence a : PSL2))
    (P : SL(2, ℝ)) (hb : inFrame P b = unipotent 1 ∨ inFrame P b = -unipotent 1)
    (z : ℍ) (hz : z ∈ translatedAxis Γ (l.equivalence a : PSL2)) :
    (P⁻¹ • z).im ≤ 1 / 2 := by
  obtain ⟨g, w, hw, rfl⟩ := mem_iUnion.mp hz
  let d := l.equivalence.symm g
  let D := (d : SL(2, ℝ))
  let Q := D⁻¹ * P
  let c := d⁻¹ * b * d
  have he : inFrame Q (c : SL(2, ℝ)) = inFrame P b := by
    dsimp only [Q, D, c, inFrame, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hh := simple_waist_height_le_half_inFrame Γ l a c ha hSimple Q (he.symm ▸ hb) w hw
  have hg : (g : PSL2) • w = D • w := by
    rw [← CoherentLift.lift_action (Deck Γ) l d]
    simp only [d, MulEquiv.apply_symm_apply]
  change (P⁻¹ • ((g : PSL2) • w)).im ≤ 1 / 2
  rw [hg]
  simpa only [Q, mul_inv_rev, inv_inv, mul_smul] using hh

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap

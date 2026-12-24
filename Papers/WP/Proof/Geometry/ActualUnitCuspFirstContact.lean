import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.Geometry.ActualBoundaryBandAtContact
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Matrix

/-! The actual unit cusp has an attained first self-contact parameter.
Double reduction by its genuine even parabolic periods gives compactness
of a set of matrix representatives without altering the lower-left entry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicModel.Axial.AxisClassification HyperbolicMargulis

private theorem unipotent_add_mul (x y : ℝ) : unipotent (x+y) = unipotent x * unipotent y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

private def actualUnipotentHom : Multiplicative ℝ →* SL(2, ℝ) where
  toFun q := unipotent q.toAdd
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent]
  map_mul' x y := unipotent_add_mul x.toAdd y.toAdd

private theorem unipotent_two_zpow (n : ℤ) : (unipotent 2) ^ n = unipotent ((n : ℝ)*2) := by
  have h := (map_zpow actualUnipotentHom (Multiplicative.ofAdd (2 : ℝ)) n).symm
  change (unipotent 2) ^ n = unipotent (n • (2 : ℝ)) at h
  simpa only [zsmul_eq_mul] using h

private theorem unipotent_two_mem_of_signed_unit (Γ : Subgroup SL(2, ℝ)) (A : SL(2, ℝ))
    (hA : A ∈ Γ) (hForm : A = unipotent 1 ∨ A = -unipotent 1) : unipotent 2 ∈ Γ := by
  have hSq : A^2 = unipotent 2 := by
    rcases hForm with rfl | rfl
    · simpa only [pow_two,one_add_one_eq_two] using (unipotent_add_mul 1 1).symm
    · rw [neg_pow_two]
      simpa only [pow_two,one_add_one_eq_two] using (unipotent_add_mul 1 1).symm
  exact hSq ▸ Γ.pow_mem hA 2

private theorem unipotent_double_entries (A : SL(2, ℝ)) (u v : ℝ) :
    let B := unipotent u * A * unipotent v
    B 1 0 = A 1 0 ∧ B 0 0 = A 0 0 + u * A 1 0 ∧ B 1 1 = A 1 1 + v * A 1 0 := by
  change ((unipotent u).val * A.val * (unipotent v).val) 1 0 = _ ∧
    ((unipotent u).val * A.val * (unipotent v).val) 0 0 = _ ∧
    ((unipotent u).val * A.val * (unipotent v).val) 1 1 = _
  simp [unipotent, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    add_comm, mul_comm]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

omit [DiscreteTopology ↥Γ] in
/-- Right and left reduction by actual cusp periods preserves the literal
lower-left entry while bounding the two normalized diagonal ratios. -/
theorem actual_signed_unit_cusp_double_reduction
    (P A : SL(2, ℝ)) (hP : P ∈ Γ) (hPForm : P = unipotent 1 ∨ P = -unipotent 1)
    (hA : A ∈ Γ) (hc : A 1 0 ≠ 0) :
    ∃ B ∈ Γ, B 1 0 = A 1 0 ∧ B 0 0 / B 1 0 ∈ Ico 0 2 ∧ B 1 1 / B 1 0 ∈ Ico 0 2 := by
  have hTwo := unipotent_two_mem_of_signed_unit Γ P hP hPForm
  obtain ⟨m,hm⟩ := exists_integer_horizontal_reduce 2 (A 0 0 / A 1 0) (by norm_num)
  obtain ⟨n,hn⟩ := exists_integer_horizontal_reduce 2 (A 1 1 / A 1 0) (by norm_num)
  let B := unipotent ((m : ℝ)*2) * A * unipotent ((n : ℝ)*2)
  have hB : B ∈ Γ := by
    dsimp only [B]
    rw [← unipotent_two_zpow m,← unipotent_two_zpow n]
    exact Γ.mul_mem (Γ.mul_mem (Γ.zpow_mem hTwo m) hA) (Γ.zpow_mem hTwo n)
  obtain ⟨hLow,hLeft,hRight⟩ := unipotent_double_entries A ((m : ℝ)*2) ((n : ℝ)*2)
  refine ⟨B,hB,hLow,?_,?_⟩
  · rw [hLow,hLeft,add_div,mul_div_cancel_right₀ _ hc]
    simpa only [abs_of_pos (by norm_num : (0 : ℝ)<2)] using hm
  · rw [hLow,hRight,add_div,mul_div_cancel_right₀ _ hc]
    simpa only [abs_of_pos (by norm_num : (0 : ℝ)<2)] using hn

private theorem isCompact_SL_entry_box (D : ℝ) :
    IsCompact {A : SL(2, ℝ) | ∀ i j, |A i j| ≤ D} := by
  let B : Set (Fin 2 → Fin 2 → ℝ) := Icc (fun _ _ => -D) (fun _ _ => D)
  have hB : IsCompact B := isCompact_Icc
  have hDet : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
    simp only [show (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) =
      (fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0) from funext Matrix.det_fin_two]
    fun_prop
  have hEmb : IsClosedEmbedding (fun A : SL(2, ℝ) => (A.val : Fin 2 → Fin 2 → ℝ)) :=
    (isClosed_singleton.preimage hDet).isClosedEmbedding_subtypeVal
  convert hEmb.isCompact_preimage hB using 1
  ext A
  constructor
  · intro h
    exact ⟨fun i j => (abs_le.mp (h i j)).1,fun i j => (abs_le.mp (h i j)).2⟩
  · rintro ⟨h₁,h₂⟩ i j
    exact abs_le.mpr ⟨h₁ i j,h₂ i j⟩

private theorem absolute_entries_le_of_normalized (A : SL(2, ℝ)) (R : ℝ)
    (hR : 1 ≤ R) (hLow : 1 ≤ |A 1 0|) (hUp : |A 1 0| ≤ R)
    (ha : A 0 0 / A 1 0 ∈ Ico 0 2) (hd : A 1 1 / A 1 0 ∈ Ico 0 2) :
    ∀ i j, |A i j| ≤ (2*R)^2 + 2*R + 1 := by
  have hc : A 1 0 ≠ 0 := fun he => by rw [he,abs_zero] at hLow; norm_num at hLow
  have hAbs (u : ℝ) (hu : u / A 1 0 ∈ Ico 0 2) : |u| ≤ 2*R := by
    calc
      |u| = |u / A 1 0| * |A 1 0| := by rw [← abs_mul,div_mul_cancel₀ _ hc]
      _ ≤ 2*R := mul_le_mul (by rw [abs_of_nonneg hu.1]; exact hu.2.le) hUp
        (abs_nonneg _) (by norm_num)
  have ha' := hAbs (A 0 0) ha
  have hd' := hAbs (A 1 1) hd
  have hDet := A.property
  rw [Matrix.det_fin_two] at hDet
  have hb : |A 0 1| ≤ (2*R)^2 + 1 := by
    have h := abs_sub (A 0 0 * A 1 1) (1 : ℝ)
    have he : A 0 1 * A 1 0 = A 0 0 * A 1 1 - 1 := by linarith only [hDet]
    rw [← he, abs_mul,abs_mul,abs_one] at h
    have hProd := mul_le_mul ha' hd' (abs_nonneg _) (by linarith : 0 ≤ 2*R)
    have hScale := le_mul_of_one_le_right (abs_nonneg (A 0 1)) hLow
    nlinarith only [h,hProd,hScale]
  intro i j
  fin_cases i <;> fin_cases j
  · change |A 0 0| ≤ _
    nlinarith only [ha',sq_nonneg (2*R)]
  · change |A 0 1| ≤ _
    linarith only [hb,hR]
  · change |A 1 0| ≤ _
    nlinarith only [hUp,hR,sq_nonneg (2*R)]
  · change |A 1 1| ≤ _
    nlinarith only [hd',sq_nonneg (2*R)]

private theorem actual_finite_lower_left_matrix_representatives
    (R : ℝ) (hR : 1 ≤ R) :
    {A : SL(2, ℝ) | A ∈ Γ ∧ 1 ≤ |A 1 0| ∧ |A 1 0| ≤ R ∧
      A 0 0 / A 1 0 ∈ Ico 0 2 ∧ A 1 1 / A 1 0 ∈ Ico 0 2}.Finite := by
  let K := {A : SL(2, ℝ) | ∀ i j, |A i j| ≤ (2*R)^2 + 2*R + 1}
  have hK : IsCompact K := isCompact_SL_entry_box _
  have hC : IsCompact ((Γ : Set SL(2, ℝ)) ∩ K) :=
    hK.inter_left (Subgroup.isClosed_of_discreteTopology (U := Γ))
  have hD : DiscreteTopology {A : SL(2, ℝ) // A ∈ (Γ : Set SL(2, ℝ)) ∩ K} :=
    DiscreteTopology.of_subset (s := (Γ : Set SL(2, ℝ))) inferInstance inter_subset_left
  exact (hC.finite (isDiscrete_iff_discreteTopology.mpr hD)).subset
    (fun A h => ⟨h.1,absolute_entries_le_of_normalized A R hR h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩)

set_option maxHeartbeats 700000 in
-- The minimizing entries are taken from one genuine finite matrix window.
/-- A discrete actual group with a signed unit parabolic has a least
nonzero lower-left magnitude, attained by an actual deck matrix. -/
theorem actual_signed_unit_cusp_minimal_lower_left
    (P : SL(2, ℝ)) (hP : P ∈ Γ) (hPForm : P = unipotent 1 ∨ P = -unipotent 1)
    (hNon : ∃ A ∈ Γ, A 1 0 ≠ 0) :
    ∃ M ∈ Γ, 1 ≤ |M 1 0| ∧ ∀ A ∈ Γ, A 1 0 ≠ 0 → |M 1 0| ≤ |A 1 0| := by
  classical
  obtain ⟨A,hA,hc⟩ := hNon
  let R := |A 1 0|
  have hR : 1 ≤ R := (signed_unit_shimizu Γ P A hP hA hPForm).resolve_left hc
  let W := {B : SL(2, ℝ) | B ∈ Γ ∧ 1 ≤ |B 1 0| ∧ |B 1 0| ≤ R ∧
    B 0 0 / B 1 0 ∈ Ico 0 2 ∧ B 1 1 / B 1 0 ∈ Ico 0 2}
  have hW : W.Finite := actual_finite_lower_left_matrix_representatives Γ R hR
  obtain ⟨B,hB,hBC,hB0,hB1⟩ := actual_signed_unit_cusp_double_reduction Γ P A hP hPForm hA hc
  have hb : B ∈ W := ⟨hB,hBC.symm ▸ hR,hBC.symm ▸ (le_rfl : R ≤ R),hB0,hB1⟩
  have hCont : Continuous (fun M : SL(2, ℝ) => |M 1 0|) := by
    fun_prop
  obtain ⟨M,hM,hMin⟩ := hW.isCompact.exists_isMinOn ⟨B,hb⟩ hCont.continuousOn
  refine ⟨M,hM.1,hM.2.1,?_⟩
  intro N hN hn
  by_cases hNR : |N 1 0| ≤ R
  · obtain ⟨D,hD,he,hD0,hD1⟩ := actual_signed_unit_cusp_double_reduction Γ P N hP hPForm hN hn
    have hNLow := (signed_unit_shimizu Γ P N hP hN hPForm).resolve_left hn
    have hd : D ∈ W := ⟨hD,he.symm ▸ hNLow,he.symm ▸ hNR,hD0,hD1⟩
    exact (hMin hd).trans_eq (congrArg abs he)
  · exact hM.2.2.1.trans (le_of_not_ge hNR)

private theorem cusp_matrix_height_le (A : SL(2, ℝ)) (z : ℍ) (magnitude : ℝ)
    (hmagnitude : 0 < magnitude) (hA : magnitude ≤ |A 1 0|) :
    (A • z).im ≤ 1 / (magnitude^2 * z.im) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  change (g • z).im ≤ _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |A.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom g z) ≤ _
  rw [A.property,abs_one,one_mul]
  have hNorm : Complex.normSq (UpperHalfPlane.denom g z) =
      (A 1 0 * z.re + A 1 1)^2 + (A 1 0 * z.im)^2 := by
    change Complex.normSq ((A 1 0 : ℂ) * (z : ℂ) + A 1 1) = _
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  have hAM : magnitude^2 ≤ (A 1 0)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hmagnitude.le hA 2
  have hPos : 0 < magnitude^2 * z.im^2 :=
    mul_pos (sq_pos_of_pos hmagnitude) (sq_pos_of_pos z.im_pos)
  have hDen : magnitude^2 * z.im^2 ≤ Complex.normSq (UpperHalfPlane.denom g z) := by
    rw [hNorm,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hAM (sq_nonneg z.im),
      sq_nonneg (A 1 0 * z.re + A 1 1)]
  calc
    _ ≤ z.im / (magnitude^2 * z.im^2) := div_le_div_of_nonneg_left z.im_pos.le hPos hDen
    _ = _ := by field_simp [hmagnitude.ne',z.im_pos.ne']

/-- The full open horoball at the first contact is strictly separated
from every original nonperipheral deck translate. Its exact height and
width are retained with the physical area bound. -/
theorem actual_signed_unit_cusp_maximal_open_band [IsCancelSMul Γ ℍ]
    (P : Γ) (hP : P ∈ primitiveParabolics Γ)
    (hPForm : (P : SL(2, ℝ)) = unipotent 1 ∨ (P : SL(2, ℝ)) = -unipotent 1)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ M : Γ, ∃ Y > 0, (M : SL(2, ℝ)) 1 0 ≠ 0 ∧
      Y = 1 / |(M : SL(2, ℝ)) 1 0| ∧
      (∀ d : Γ, (d : SL(2, ℝ)) 1 0 ≠ 0 → ∀ z : ℍ, Y < z.im →
        ((d : SL(2, ℝ)) • z).im < Y) ∧
      (∀ y > Y, InjOn (OrbitSurface.projection Γ) (horoballStrip 1 y)) ∧
      (∃ z : ℍ, z.im = Y ∧ ((M : SL(2, ℝ)) • z).im = Y) ∧
      1 / Y ≤ (OrbitSurface.area Γ univ).toReal := by
  have hP' : inFrame (1 : SL(2, ℝ)) P = unipotent 1 ∨
      inFrame (1 : SL(2, ℝ)) P = -unipotent 1 := by simpa [inFrame] using hPForm
  have hNon : ∃ A ∈ Γ, A 1 0 ≠ 0 := by
    by_contra! hAll
    apply hArea
    apply WP.V5.Stage1.CyclicMetric.area_univ_top_of_cyclic Γ
    refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨P,top_unique ?_⟩
    intro d _
    have hC : inFrame (1 : SL(2, ℝ)) d 1 0 = 0 := by
      simpa [inFrame] using hAll d d.property
    obtain ⟨n,hn⟩ := upper_in_frame_is_power Γ 1 P d hP hP' hC
    exact ⟨n,hn.symm⟩
  obtain ⟨M,hM,hLow,hMin⟩ := actual_signed_unit_cusp_minimal_lower_left Γ P P.property hPForm hNon
  let magnitude := |M 1 0|
  have hmagnitude : 0 < magnitude := zero_lt_one.trans_le hLow
  have hc : M 1 0 ≠ 0 := abs_pos.mp hmagnitude
  let Y := 1 / magnitude
  have hY : 0 < Y := one_div_pos.mpr hmagnitude
  have hOpen (d : Γ) (hd : (d : SL(2, ℝ)) 1 0 ≠ 0) (z : ℍ) (hz : Y < z.im) :
      ((d : SL(2, ℝ)) • z).im < Y := by
    have hHeight := cusp_matrix_height_le d z magnitude hmagnitude (hMin d d.property hd)
    apply hHeight.trans_lt
    apply (div_lt_iff₀ (mul_pos (sq_pos_of_pos hmagnitude) z.im_pos)).mpr
    have hExact : magnitude*Y = 1 := by
      dsimp only [Y]
      field_simp [hmagnitude.ne']
    have hSq := congrArg (fun r : ℝ => r^2) hExact
    have hStrict := mul_lt_mul_of_pos_left hz (mul_pos (sq_pos_of_pos hmagnitude) hY)
    nlinarith only [hSq,hStrict]
  have hBand (y : ℝ) (hy : Y < y) : InjOn (OrbitSurface.projection Γ) (horoballStrip 1 y) := by
    intro z hz w hw he
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp he
    by_cases hZero : (d : SL(2, ℝ)) 1 0 = 0
    · obtain ⟨n,hn⟩ := upper_in_frame_is_power Γ 1 P d hP hP' (by simpa [inFrame] using hZero)
      have hShift := framed_parabolic_zpow (1 : SL(2, ℝ)) P 1 hP' n z
      change (d : SL(2, ℝ)) • z = w at hd
      rw [hn,Subgroup.coe_zpow] at hd
      simp only [one_smul,mul_one] at hShift
      have hw' : z.re + (n : ℝ) * 1 ∈ Ico 0 |(1 : ℝ)| := by
        have hX := congrArg UpperHalfPlane.re (hShift.symm.trans hd)
        rw [UpperHalfPlane.vadd_re] at hX
        simpa only [abs_one,mul_one,add_comm,hX] using hw.1
      have hn0 := integer_horizontal_reduce_unique 1 z.re (by norm_num) n
        (by simpa only [abs_one] using hz.1) hw'
      simpa only [hn0,zpow_zero,one_smul] using hd
    · have hw' := hOpen d hZero z (hy.trans hz.2)
      change (d : SL(2, ℝ)) • z = w at hd
      rw [hd] at hw'
      exact (hw'.not_ge (hy.trans hw.2).le).elim
  have hTangency : ∃ z : ℍ, z.im = Y ∧ (M • z).im = Y := by
    let z : ℍ := ⟨⟨-(M 1 1 / M 1 0),Y⟩,hY⟩
    have hZ : z.im = Y := rfl
    let g := Matrix.SpecialLinearGroup.mapGL ℝ M
    refine ⟨z,hZ,?_⟩
    change (g • z).im = Y
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change |M.val.det| * Y / Complex.normSq (UpperHalfPlane.denom g z) = Y
    rw [M.property,abs_one,one_mul]
    have hNorm : Complex.normSq (UpperHalfPlane.denom g z) =
        (M 1 0 * z.re + M 1 1)^2 + (M 1 0 * z.im)^2 := by
      change Complex.normSq ((M 1 0 : ℂ) * (z : ℂ) + M 1 1) = _
      simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
    rw [hNorm,hZ,show z.re = -(M 1 1 / M 1 0) from rfl]
    have hReal : M 1 0 * -(M 1 1 / M 1 0) + M 1 1 = 0 := by field_simp; ring
    rw [hReal,zero_pow (by norm_num),zero_add,mul_pow]
    change Y / ((M 1 0)^2 * (1 / |M 1 0|)^2) = Y
    rw [div_pow,one_pow,sq_abs,mul_one_div,div_self (pow_ne_zero _ hc),div_one]
  refine ⟨⟨M,hM⟩,Y,hY,hc,rfl,hOpen,hBand,hTangency,?_⟩
  apply actual_cusp_front_width_le_at_contact Γ (1 : SL(2, ℝ)) 1 Y zero_le_one hY univ hArea
  intro y hy
  have he : (⇑(Homeomorph.smul (1 : SL(2, ℝ))) : ℍ → ℍ) = id := by
    funext x
    change (1 : SL(2, ℝ)) • x = x
    exact one_smul _ x
  rw [he,image_id]
  exact ⟨hBand y hy,subset_univ _⟩

/-- The attained loss of injectivity for the open cusp has an exact pair
of horocycle points on the threshold. Its width is bounded by actual area. -/
theorem actual_signed_unit_cusp_first_self_contact [IsCancelSMul Γ ℍ]
    (P : Γ) (hP : P ∈ primitiveParabolics Γ)
    (hPForm : (P : SL(2, ℝ)) = unipotent 1 ∨ (P : SL(2, ℝ)) = -unipotent 1)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ M : Γ, ∃ Y > 0, (M : SL(2, ℝ)) 1 0 ≠ 0 ∧
      (∀ y > Y, InjOn (OrbitSurface.projection Γ) (horoballStrip 1 y)) ∧
      (∃ z : ℍ, z.im = Y ∧ ((M : SL(2, ℝ)) • z).im = Y) ∧
      1 / Y ≤ (OrbitSurface.area Γ univ).toReal := by
  obtain ⟨M,Y,hY,hc,_,_,hBand,hContact,hBound⟩ :=
    actual_signed_unit_cusp_maximal_open_band Γ P hP hPForm hArea
  exact ⟨M,Y,hY,hc,hBand,hContact,hBound⟩

/-- At an actual first-touching unit cusp a genuine hyperbolic word has
translation length bounded only by the original finite area. -/
theorem actual_unit_cusp_exists_area_bounded_hyperbolic_word [IsCancelSMul Γ ℍ]
    (P : Γ) (hP : P ∈ primitiveParabolics Γ)
    (hUnit : (P : SL(2, ℝ)) = unipotent 1 ∨ (P : SL(2, ℝ)) = -unipotent 1)
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ G : Γ, 2 < |Matrix.trace (G : SL(2, ℝ)).val| ∧
      Axial.translationLength G ≤ 2 * Real.arcosh (1+(OrbitSurface.area Γ univ).toReal) := by
  obtain ⟨M,Y,hY,hc,_,⟨z,hZ,hMz⟩,hArea⟩ :=
    actual_signed_unit_cusp_first_self_contact Γ P hP hUnit hFinite
  let c : ℝ := (M : SL(2, ℝ)) 1 0
  have hcPos : 0 < |c| := abs_pos.mpr hc
  have hHeight := cusp_matrix_height_le M z |c| hcPos (le_rfl : |c| ≤ |c|)
  rw [hZ,hMz] at hHeight
  have hYY := (le_div_iff₀ (mul_pos (sq_pos_of_pos hcPos) hY)).mp hHeight
  have hSq : (|c| * Y)^2 ≤ (1:ℝ)^2 := by nlinarith only [hYY]
  have hBound := ((le_div_iff₀ hY).mpr
    ((sq_le_sq₀ (mul_nonneg hcPos.le hY.le) zero_le_one).mp hSq)).trans hArea
  let s : ℝ := 2*|c|
  let t : ℝ := Matrix.trace (M : SL(2, ℝ)).val
  have hs : 0 < s := mul_pos (by norm_num) hcPos
  let n : ℤ := ⌊(2-t)/s⌋+1
  have hTop := (le_div_iff₀ hs).mp (Int.floor_le ((2-t)/s))
  have hBot := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one ((2-t)/s))
  have hNS : (n : ℝ) = (⌊(2-t)/s⌋ : ℤ) + 1 := by simp [n]
  have hSmall : t+(n : ℝ)*s ≤ 2+s := by rw [hNS]; nlinarith only [hTop]
  have hLarge : 2 < t+(n : ℝ)*s := by rw [hNS]; nlinarith only [hBot]
  let m : ℤ := if 0 ≤ c then n else -n
  have hMC : (m : ℝ)*2*c = (n : ℝ)*s := by
    dsimp [m,s]
    split_ifs with he
    · rw [abs_of_nonneg he]
      ring
    · rw [Int.cast_neg,abs_of_neg (lt_of_not_ge he)]
      ring
  have hP₂ := unipotent_two_mem_of_signed_unit Γ P P.property hUnit
  let G : Γ := ⟨(unipotent 2)^m * M,Γ.mul_mem (Γ.zpow_mem hP₂ m) M.property⟩
  have hTr : Matrix.trace (G : SL(2, ℝ)).val = t+(n : ℝ)*s := by
    change Matrix.trace (((unipotent 2)^m * (M : SL(2, ℝ))).val) = _
    rw [unipotent_two_zpow]
    change (∑ i : Fin 2, (unipotent ((m : ℝ)*2) * (M : SL(2, ℝ))) i i) = _
    rw [Fin.sum_univ_two]
    obtain ⟨_,h₀,h₁⟩ := unipotent_double_entries M ((m : ℝ)*2) 0
    rw [show unipotent 0 = (1 : SL(2, ℝ)) from actualUnipotentHom.map_one] at h₀ h₁
    simp only [mul_one,zero_mul,add_zero] at h₀ h₁
    rw [h₀,h₁]
    change (M : SL(2, ℝ)) 0 0 + (m : ℝ)*2*c + (M : SL(2, ℝ)) 1 1 = _
    rw [hMC,show t = (M : SL(2, ℝ)) 0 0 + (M : SL(2, ℝ)) 1 1 from
      Fin.sum_univ_two _]
    ring
  have hAbs : |Matrix.trace (G : SL(2, ℝ)).val| = t+(n : ℝ)*s := by
    rw [hTr,abs_of_pos (by linarith only [hLarge])]
  have hHyp : 2 < |Matrix.trace (G : SL(2, ℝ)).val| := hAbs.symm ▸ hLarge
  refine ⟨G,hHyp,?_⟩
  rw [Axial.Classification.translationLength_eq_arcosh G hHyp,hAbs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Real.arcosh_le_arcosh (by linarith only [hLarge]) (by positivity)).mpr
  dsimp [s] at hSmall
  linarith only [hSmall,hBound]

end WP.Geometry.HyperbolicCusps

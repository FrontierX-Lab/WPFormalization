import Papers.WP.Proof.Geometry.HyperbolicDirichletInteriors
import Papers.WP.Proof.Geometry.KleinGeodesics
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual bounded nonidentity displacement values, together with the
fixed cap 1. The true mover set is constructed, rather than supplied. -/
def displacementValues (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) : Finset ℝ := by
  classical
  exact insert 1 (((localMovers Γ o 1).erase 1).image (fun γ : Γ => dist o (γ • o)))

theorem displacementValues_nonempty (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) :
    (displacementValues Γ o).Nonempty := by
  classical
  exact Finset.insert_nonempty _ _

def displacementGap (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) : ℝ :=
  (displacementValues Γ o).min' (displacementValues_nonempty Γ o)

theorem displacementGap_pos (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) : 0 < displacementGap Γ o := by
  classical
  have hm := Finset.min'_mem (displacementValues Γ o) (displacementValues_nonempty Γ o)
  change displacementGap Γ o ∈ displacementValues Γ o at hm
  simp only [displacementValues, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hm
  rcases hm with he | ⟨γ, ⟨hγ, _⟩, he⟩
  · rw [he]
    norm_num
  · rw [← he]
    apply dist_pos.mpr
    intro hfix
    exact hγ (IsCancelSMul.eq_one_of_smul hfix.symm)

theorem displacementGap_le_one (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) :
    displacementGap Γ o ≤ 1 := by
  classical
  exact Finset.min'_le _ 1 (Finset.mem_insert_self _ _)

theorem displacementGap_le_mover (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (γ : Γ) (hγ : γ ≠ 1) : displacementGap Γ o ≤ dist o (γ • o) := by
  classical
  by_cases hm : γ ∈ localMovers Γ o 1
  · apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨γ, Finset.mem_erase.mpr ⟨hγ, hm⟩, rfl⟩
  · have hdist : 2 < dist o (γ • o) := by
      rw [mem_localMovers] at hm
      norm_num at hm
      exact hm
    exact (displacementGap_le_one Γ o).trans (by linarith)

def dirichletRadius (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) : ℝ :=
  displacementGap Γ o / 3

theorem dirichletRadius_pos (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) : 0 < dirichletRadius Γ o :=
  div_pos (displacementGap_pos Γ o) (by norm_num)

theorem explicit_radius_separation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o z : ℍ) (hz : z ∈ ball o (dirichletRadius Γ o))
    (γ : Γ) (hγ : γ ≠ 1) : dist z o + dirichletRadius Γ o < dist z (γ • o) := by
  have hg := displacementGap_le_mover Γ o γ hγ
  have ht := dist_triangle o z (γ • o)
  rw [dist_comm o z] at ht
  change dist z o < displacementGap Γ o / 3 at hz
  dsimp only [dirichletRadius]
  linarith

theorem explicit_ball_subset_interior (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) :
    ball o (dirichletRadius Γ o) ⊆ interior (dirichletCell Γ o) := by
  apply interior_maximal ?_ isOpen_ball
  intro z hz γ
  by_cases hγ : γ = 1
  · subst γ
    simp
  · have hsep := explicit_radius_separation Γ o z hz γ hγ
    have hr := dirichletRadius_pos Γ o
    linarith

/-- The actual distance comparison becomes an affine half-plane in the
unchanged Klein coordinates. -/
def kleinDistanceForm (o q : ℍ) (w : ℂ) : ℝ :=
  let A := q.im - o.im
  let B := 2 * (o.im * q.re - q.im * o.re)
  let C := q.im * (o.re ^ 2 + o.im ^ 2) - o.im * (q.re ^ 2 + q.im ^ 2)
  (A + C) + B * w.re + (A - C) * w.im

theorem kleinDistanceForm_identity (o q z : ℍ) :
    kleinDenom z * kleinDistanceForm o q (klein z) = 2 * distancePolynomial o q z := by
  have hD : kleinDenom z ≠ 0 := (kleinDenom_pos z).ne'
  simp only [kleinDistanceForm, klein, distancePolynomial]
  dsimp only [kleinDenom] at *
  field_simp
  ring

theorem dist_le_iff_klein_halfplane (o q z : ℍ) :
    dist z o ≤ dist z q ↔ kleinDistanceForm o q (klein z) ≤ 0 := by
  rw [dist_le_iff_distancePolynomial_nonpos]
  have he := kleinDistanceForm_identity o q z
  have hiff : kleinDenom z * kleinDistanceForm o q (klein z) ≤ 0 ↔
      kleinDistanceForm o q (klein z) ≤ 0 := by
    simpa only [mul_zero] using
      (mul_le_mul_iff_right₀ (kleinDenom_pos z) :
        kleinDenom z * kleinDistanceForm o q (klein z) ≤ kleinDenom z * 0 ↔ _)
  constructor
  · intro hp
    apply hiff.mp
    rw [he]
    linarith
  · intro hf
    have hp := hiff.mpr hf
    rw [he] at hp
    linarith

theorem kleinDistanceForm_combo (o q : ℍ) (v w : ℂ) (a b : ℝ) (hab : a + b = 1) :
    kleinDistanceForm o q (a • v + b • w) =
      a * kleinDistanceForm o q v + b * kleinDistanceForm o q w := by
  simp only [kleinDistanceForm, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination
    -(q.im - o.im + (q.im * (o.re ^ 2 + o.im ^ 2) -
      o.im * (q.re ^ 2 + q.im ^ 2))) * hab

theorem convex_klein_halfplane (o q : ℍ) : Convex ℝ {w : ℂ | kleinDistanceForm o q w ≤ 0} := by
  intro v hv w hw a b ha hb hab
  change kleinDistanceForm o q (a • v + b • w) ≤ 0
  rw [kleinDistanceForm_combo o q v w a b hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hv)
    (mul_nonpos_of_nonneg_of_nonpos hb hw)

theorem klein_image_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) :
    klein '' dirichletCell Γ o = Metric.ball 0 1 ∩
      {w : ℂ | ∀ γ : Γ, kleinDistanceForm o (γ • o) w ≤ 0} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z, ?_⟩
    exact fun γ => (dist_le_iff_klein_halfplane o (γ • o) z).mp (hz γ)
  · rintro ⟨hw, hf⟩
    let z : ℍ := kleinHomeomorph.symm ⟨w, hw⟩
    have hz : klein z = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw⟩)
    refine ⟨z, ?_, hz⟩
    intro γ
    apply (dist_le_iff_klein_halfplane o (γ • o) z).mpr
    simpa only [hz] using hf γ

theorem convex_klein_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) :
    Convex ℝ (klein '' dirichletCell Γ o) := by
  rw [klein_image_dirichletCell]
  apply (convex_ball (0 : ℂ) 1).inter
  intro v hv w hw a b ha hb hab γ
  exact convex_klein_halfplane o (γ • o) (hv γ) (hw γ) ha hb hab

/-- A true inverse-Klein chord in the original upper half-plane. -/
def kleinSegment (p q : ℍ) (t : Icc (0 : ℝ) 1) : ℍ :=
  kleinHomeomorph.symm ⟨(1 - (t : ℝ)) • klein p + (t : ℝ) • klein q,
    (convex_ball (0 : ℂ) 1)
      (by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one p)
      (by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one q)
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

theorem klein_kleinSegment (p q : ℍ) (t : Icc (0 : ℝ) 1) :
    klein (kleinSegment p q t) = (1 - (t : ℝ)) • klein p + (t : ℝ) • klein q :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

theorem kleinSegment_zero (p q : ℍ) : kleinSegment p q ⟨0, by norm_num⟩ = p := by
  apply klein_injective
  rw [klein_kleinSegment]
  simp

theorem kleinSegment_one (p q : ℍ) : kleinSegment p q ⟨1, by norm_num⟩ = q := by
  apply klein_injective
  rw [klein_kleinSegment]
  simp

theorem kleinSegment_same (p : ℍ) (t : Icc (0 : ℝ) 1) : kleinSegment p p t = p := by
  apply klein_injective
  rw [klein_kleinSegment, ← add_smul, sub_add_cancel, one_smul]

theorem kleinSegment_mem_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o p q : ℍ)
    (hp : p ∈ dirichletCell Γ o) (hq : q ∈ dirichletCell Γ o) (t : Icc (0 : ℝ) 1) :
    kleinSegment p q t ∈ dirichletCell Γ o := by
  have hm := convex_klein_dirichletCell Γ o (show klein p ∈ klein '' dirichletCell Γ o from
    ⟨p, hp, rfl⟩) (show klein q ∈ klein '' dirichletCell Γ o from ⟨q, hq, rfl⟩)
    (sub_nonneg.mpr t.property.2) t.property.1 (show 1 - (t : ℝ) + (t : ℝ) = 1 by ring)
  rw [← klein_kleinSegment] at hm
  obtain ⟨z, hz, he⟩ := hm
  exact klein_injective he ▸ hz

theorem continuous_kleinSegment (p : ℍ) :
    Continuous (fun x : ℍ × Icc (0 : ℝ) 1 => kleinSegment p x.1 x.2) := by
  have ht : Continuous (fun x : ℍ × Icc (0 : ℝ) 1 => (x.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hk : Continuous (fun x : ℍ × Icc (0 : ℝ) 1 => klein x.1) :=
    continuous_klein.comp continuous_fst
  exact kleinHomeomorph.symm.continuous.comp
    ((((continuous_const.sub ht).smul continuous_const).add (ht.smul hk)).subtype_mk _)

def dirichletContraction (Γ : Subgroup SL(2, ℝ)) (o : ℍ)
    (x : dirichletCell Γ o) (t : Icc (0 : ℝ) 1) : dirichletCell Γ o :=
  ⟨kleinSegment o x.val t,
    kleinSegment_mem_dirichletCell Γ o o x.val (center_mem_dirichletCell Γ o) x.property t⟩

theorem continuous_dirichletContraction (Γ : Subgroup SL(2, ℝ)) (o : ℍ) :
    Continuous (fun x : dirichletCell Γ o × Icc (0 : ℝ) 1 =>
      dirichletContraction Γ o x.1 x.2) :=
  ((continuous_kleinSegment o).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

theorem dirichletContraction_zero (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (x : dirichletCell Γ o) :
    (dirichletContraction Γ o x ⟨0, by norm_num⟩ : ℍ) = o := kleinSegment_zero o x.val

theorem dirichletContraction_one (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (x : dirichletCell Γ o) :
    dirichletContraction Γ o x ⟨1, by norm_num⟩ = x := Subtype.ext (kleinSegment_one o x.val)

theorem kleinCircleForm_combo (c R : ℝ) (v w : ℂ) (a b : ℝ) (hab : a + b = 1) :
    kleinCircleForm c R (a • v + b • w) =
      a * kleinCircleForm c R v + b * kleinCircleForm c R w := by
  simp only [kleinCircleForm, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination -(1 + c ^ 2 - R ^ 2) * hab

theorem kleinVerticalForm_combo (c : ℝ) (v w : ℂ) (a b : ℝ) (hab : a + b = 1) :
    kleinVerticalForm c (a • v + b • w) =
      a * kleinVerticalForm c v + b * kleinVerticalForm c w := by
  simp only [kleinVerticalForm, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  linear_combination c * hab

/-- The actual inverse-Klein chord lies on a genuine isometric line for the
original Poincare metric. Its affine parameter is not asserted to have unit speed. -/
theorem kleinSegment_isometric_line (p q : ℍ) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧ p ∈ range γ ∧ q ∈ range γ ∧
      ∀ t : Icc (0 : ℝ) 1, kleinSegment p q t ∈ range γ := by
  by_cases hx : p.re = q.re
  · obtain ⟨γ, hγ, hr⟩ := vertical_isometric_line p.re
    refine ⟨γ, hγ, ?_, ?_, ?_⟩
    · rw [hr]
      rfl
    · rw [hr]
      exact hx.symm
    · intro t
      rw [hr]
      apply (kleinVerticalForm_zero_iff p.re _).mp
      rw [klein_kleinSegment, kleinVerticalForm_combo _ _ _ _ _ (by ring)]
      rw [(kleinVerticalForm_zero_iff p.re p).mpr rfl,
        (kleinVerticalForm_zero_iff p.re q).mpr hx.symm]
      ring
  · let c := (q.re ^ 2 + q.im ^ 2 - p.re ^ 2 - p.im ^ 2) / (2 * (q.re - p.re))
    let R := Real.sqrt ((p.re - c) ^ 2 + p.im ^ 2)
    have hc : 2 * (q.re - p.re) * c =
        q.re ^ 2 + q.im ^ 2 - p.re ^ 2 - p.im ^ 2 := by
      dsimp only [c]
      field_simp
    have hpos : 0 < (p.re - c) ^ 2 + p.im ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos p.im_pos)
    have hR : 0 < R := Real.sqrt_pos.mpr hpos
    have hp : (p.re - c) ^ 2 + p.im ^ 2 = R ^ 2 :=
      (Real.sq_sqrt hpos.le).symm
    have hq : (q.re - c) ^ 2 + q.im ^ 2 = R ^ 2 := by nlinarith only [hc, hp]
    obtain ⟨γ, hγ, hr⟩ := semicircle_isometric_line c R hR
    refine ⟨γ, hγ, ?_, ?_, ?_⟩
    · rw [hr]
      exact hp
    · rw [hr]
      exact hq
    · intro t
      rw [hr]
      apply (kleinCircleForm_zero_iff c R _).mp
      rw [klein_kleinSegment, kleinCircleForm_combo _ _ _ _ _ _ (by ring)]
      rw [(kleinCircleForm_zero_iff c R p).mpr hp,
        (kleinCircleForm_zero_iff c R q).mpr hq]
      ring

/-- Any two points in the actual cell are joined inside the cell by a closed
interval of a genuine isometric real line, for the original hyperbolic metric. -/
theorem exists_isometric_interval_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o p q : ℍ)
    (hp : p ∈ dirichletCell Γ o) (hq : q ∈ dirichletCell Γ o) :
    ∃ γ : ℝ → ℍ, ∃ a b : ℝ, Isometry γ ∧ γ a = p ∧ γ b = q ∧
      γ '' uIcc a b ⊆ dirichletCell Γ o := by
  obtain ⟨γ, hγ, _, _, hpath⟩ := kleinSegment_isometric_line p q
  let e := hγ.isometryEquivOnRange
  let k (t : Icc (0 : ℝ) 1) : range γ := ⟨kleinSegment p q t, hpath t⟩
  have hk : Continuous k := by
    exact ((continuous_kleinSegment p).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _
  let s : Icc (0 : ℝ) 1 → ℝ := fun t => e.symm (k t)
  have hs : Continuous s := e.symm.continuous.comp hk
  have he (t : Icc (0 : ℝ) 1) : γ (s t) = kleinSegment p q t :=
    congrArg Subtype.val (e.apply_symm_apply (k t))
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  refine ⟨γ, s t₀, s t₁, hγ, ?_, ?_, ?_⟩
  · exact (he t₀).trans (kleinSegment_zero p q)
  · exact (he t₁).trans (kleinSegment_one p q)
  · rintro z ⟨u, hu, rfl⟩
    have hmem : u ∈ range s := (isPreconnected_range hs).ordConnected.uIcc_subset
      (mem_range_self t₀) (mem_range_self t₁) hu
    obtain ⟨t, rfl⟩ := hmem
    rw [he]
    exact kleinSegment_mem_dirichletCell Γ o p q hp hq t

end WP.Geometry.HyperbolicDirichlet

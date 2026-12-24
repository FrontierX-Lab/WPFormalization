import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalParabolicGreenModel

/-! Class-by-class regrouping of the entire actual parabolic Green row. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2, ℝ))

private abbrev ParabolicDeckElement :=
  {a : Γ // (a : SL(2, ℝ)).val.IsParabolic}

/-- All actual nonidentity parabolic conjugacy classes of the original deck. -/
def OriginalParabolicGreenClasses :=
  Set.range (fun a : ParabolicDeckElement Γ => ConjClasses.mk a.val)

/-- An original deck representative of the given actual conjugacy class. -/
def originalParabolicGreenRepresentative (C : OriginalParabolicGreenClasses Γ) : Γ :=
  C.property.choose.val

theorem original_parabolic_green_representative_parabolic (C : OriginalParabolicGreenClasses Γ) :
    ((originalParabolicGreenRepresentative Γ C) : SL(2, ℝ)).val.IsParabolic :=
  C.property.choose.property

private def parabolicClassLabel (a : ParabolicDeckElement Γ) : OriginalParabolicGreenClasses Γ :=
  ⟨ConjClasses.mk a.val, a, rfl⟩

private theorem parabolic_of_conjugate [IsCancelSMul Γ ℍ] (a g : Γ)
    (ha : (a : SL(2, ℝ)).val.IsParabolic) :
    ((g*a*g⁻¹ : Γ) : SL(2, ℝ)).val.IsParabolic := by
  have ha₁ : a ≠ 1 := by
    intro he
    subst a
    exact ha.1 ⟨1, by simp⟩
  have hg₁ : g*a*g⁻¹ ≠ (1 : Γ) := by
    change (MulAut.conj g) a ≠ 1
    rw [← map_one (MulAut.conj g)]
    exact (MulAut.conj g).injective.ne ha₁
  apply (sl_parabolic_iff_trace Γ _ hg₁).2
  simpa only [Subgroup.coe_mul,Subgroup.coe_inv,Axial.trace_conjugate] using
    matrix_parabolic_trace (a : SL(2, ℝ)) ha

private def classFiberEquiv [IsCancelSMul Γ ℍ] (C : OriginalParabolicGreenClasses Γ) :
    {b : Γ // ∃ g : Γ, b = g*(originalParabolicGreenRepresentative Γ C)*g⁻¹} ≃
      {a : ParabolicDeckElement Γ // parabolicClassLabel Γ a = C} where
  toFun b := by
    let a := originalParabolicGreenRepresentative Γ C
    have hb : (b.val : SL(2, ℝ)).val.IsParabolic := by
      obtain ⟨g,hg⟩ := b.property
      rw [hg]
      exact parabolic_of_conjugate Γ a g (original_parabolic_green_representative_parabolic Γ C)
    refine ⟨⟨b.val,hb⟩,Subtype.ext ?_⟩
    change ConjClasses.mk b.val = C.val
    rw [← C.property.choose_spec]
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    apply IsConj.symm
    exact isConj_iff.mpr ⟨b.property.choose,b.property.choose_spec.symm⟩
  invFun b := by
    refine ⟨b.val.val,?_⟩
    have h : ConjClasses.mk b.val.val = C.val := congrArg Subtype.val b.property
    rw [← C.property.choose_spec] at h
    obtain ⟨g,hg⟩ := isConj_iff.mp ((ConjClasses.mk_eq_mk_iff_isConj.mp h).symm)
    exact ⟨g,hg.symm⟩
  left_inv b := Subtype.ext rfl
  right_inv b := Subtype.ext (Subtype.ext rfl)

private def originalParabolicClassGreenRow (r : ℝ) (C : OriginalParabolicGreenClasses Γ)
    (z : ℍ) : ℝ :=
  ∑' d : {b : Γ // ∃ g : Γ, b = g*(originalParabolicGreenRepresentative Γ C)*g⁻¹},
    (freeHyperbolicGreenProfile (r : ℂ) (dist z (d.val • z))).re

private theorem parabolicGreenClassRows_and_sum
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (r : ℝ) (hr : 1 < r) (z : ℍ) :
    Summable (fun C => originalParabolicClassGreenRow Γ r C z) ∧
      originalParabolicGreenDiagonal Γ r z =
        ∑' C : OriginalParabolicGreenClasses Γ, originalParabolicClassGreenRow Γ r C z := by
  let label := parabolicClassLabel Γ
  let F (a : Γ) := (freeHyperbolicGreenProfile (r : ℂ) (dist z (a • z))).re
  let A := Σ C : OriginalParabolicGreenClasses Γ,
    {b : Γ // ∃ g : Γ, b = g*(originalParabolicGreenRepresentative Γ C)*g⁻¹}
  let e : A ≃ ParabolicDeckElement Γ :=
    (Equiv.sigmaCongrRight (classFiberEquiv Γ)).trans (Equiv.sigmaFiberEquiv label)
  have hF : Summable F := (actual_free_green_lift_abs_summable Γ r hr z z).of_norm_bounded
    (fun _ => Complex.abs_re_le_norm _)
  have hP : Summable (fun a : ParabolicDeckElement Γ => F a.val) := hF.subtype _
  have hA : Summable (fun a : A => F a.2.val) := by
    change Summable ((fun a : ParabolicDeckElement Γ => F a.val) ∘ e)
    exact e.summable_iff.mpr hP
  refine ⟨hA.sigma,?_⟩
  change (∑' a : ParabolicDeckElement Γ, F a.val) =
    ∑' C : OriginalParabolicGreenClasses Γ,
      ∑' d : {b : Γ // ∃ g : Γ, b = g*(originalParabolicGreenRepresentative Γ C)*g⁻¹},
        F d.val
  calc
    _ = ∑' a : A, F a.2.val := (e.tsum_eq (fun a : ParabolicDeckElement Γ => F a.val)).symm
    _ = _ := hA.tsum_sigma

/-- The full original parabolic contribution is the sum of the actual
conjugacy-class Green rows. Every row can use its physical primitive model. -/
theorem original_parabolic_green_diagonal_class_sum
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (r : ℝ) (hr : 1 < r) (z : ℍ) :
    originalParabolicGreenDiagonal Γ r z =
      ∑' C : OriginalParabolicGreenClasses Γ,
        ∑' d : {b : Γ // ∃ g : Γ, b = g*(originalParabolicGreenRepresentative Γ C)*g⁻¹},
          (freeHyperbolicGreenProfile (r : ℂ) (dist z (d.val • z))).re :=
  (parabolicGreenClassRows_and_sum Γ r hr z).2

/-- An integrable cutoff-weighted original parabolic diagonal decomposes
into integrable actual parabolic class rows over the same original
fundamental domain. -/
theorem original_parabolic_green_weighted_integral_class_sum
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (r : ℝ) (hr : 1 < r)
    (w : OrbitSurface Γ → ℝ) (hw : Measurable w)
    (hi : IntegrableOn (fun z => w (OrbitSurface.projection Γ z) *
      originalParabolicGreenDiagonal Γ r z) (OrbitSurface.fundamentalDomain Γ)) :
    let row (C : OriginalParabolicGreenClasses Γ) (z : ℍ) :=
      w (OrbitSurface.projection Γ z) *
        ∑' d : {b : Γ // ∃ g : Γ, b = g*(originalParabolicGreenRepresentative Γ C)*g⁻¹},
          (freeHyperbolicGreenProfile (r : ℂ) (dist z (d.val • z))).re
    (∀ C, IntegrableOn (row C) (OrbitSurface.fundamentalDomain Γ)) ∧
      (∫ z in OrbitSurface.fundamentalDomain Γ,
        w (OrbitSurface.projection Γ z) * originalParabolicGreenDiagonal Γ r z) =
      ∑' C, ∫ z in OrbitSurface.fundamentalDomain Γ, row C z := by
  intro row
  let _ : Countable (OriginalParabolicGreenClasses Γ) :=
    (Set.countable_range (fun a : ParabolicDeckElement Γ => ConjClasses.mk a.val)).to_subtype
  let D := OrbitSurface.fundamentalDomain Γ
  let μ := (volume : Measure ℍ).restrict D
  let W (z : ℍ) := w (OrbitSurface.projection Γ z)
  let P := originalParabolicGreenDiagonal Γ r
  let R := originalParabolicClassGreenRow Γ r
  have hR (C : OriginalParabolicGreenClasses Γ) (z : ℍ) : 0 ≤ R C z := by
    apply tsum_nonneg
    intro d
    have hd : (d.val : SL(2, ℝ)).val.IsParabolic := by
      obtain ⟨g,hg⟩ := d.property
      rw [hg]
      exact parabolic_of_conjugate Γ _ g (original_parabolic_green_representative_parabolic Γ C)
    have hpos : 0 < dist z (d.val • z) := by
      apply dist_pos.mpr
      intro he
      have hd₁ : d.val = 1 := IsCancelSMul.right_cancel _ _ z
        (by rw [one_smul]; exact he.symm)
      rw [hd₁] at hd
      exact hd.1 ⟨1, by simp⟩
    exact free_hyperbolic_green_profile_re_nonneg r _ hr hpos
  have hW : Measurable W := hw.comp (OrbitSurface.measurable_projection Γ)
  have hRow (C : OriginalParabolicGreenClasses Γ) : Measurable (row C) := by
    apply hW.mul
    apply Measurable.tsum
    intro a
    exact (Complex.continuous_re.measurable.comp (free_hyperbolic_green_profile_measurable r hr)).comp
      ((continuous_id.dist (continuous_const_smul (a.val : SL(2, ℝ)))).measurable)
  have hNorm : (∑' C, ∫⁻ z, ‖row C z‖ₑ ∂μ) = ∫⁻ z, ‖W z * P z‖ₑ ∂μ := by
    rw [← lintegral_tsum (fun C => (hRow C).enorm.aemeasurable)]
    apply lintegral_congr
    intro z
    obtain ⟨hSummable,hEq⟩ := parabolicGreenClassRows_and_sum Γ r hr z
    have hEq' : P z = ∑' C, R C z := hEq
    have hp : 0 ≤ P z := by rw [hEq']; exact tsum_nonneg (fun C => hR C z)
    have hTerm (C : OriginalParabolicGreenClasses Γ) :
        ‖row C z‖ₑ = ENNReal.ofReal (|W z| * R C z) := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      change ENNReal.ofReal |W z * R C z| = _
      rw [abs_mul, abs_of_nonneg (hR C z)]
    simp_rw [hTerm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun C => mul_nonneg (abs_nonneg _) (hR C z))
      (hSummable.mul_left |W z|), tsum_mul_left, ← hEq']
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have hAbs : (∑' C, ∫⁻ z, ‖row C z‖ₑ ∂μ) ≠ ⊤ := by
    rw [hNorm]
    exact hi.2.ne
  refine ⟨?_,?_⟩
  · intro C
    refine ⟨(hRow C).aestronglyMeasurable,?_⟩
    exact (ENNReal.le_tsum (f := fun J => ∫⁻ z, ‖row J z‖ₑ ∂μ) C).trans_lt hAbs.lt_top
  have hPoint (z : ℍ) : W z * P z = ∑' C, row C z := by
    change W z * P z = ∑' C, W z * R C z
    rw [tsum_mul_left]
    rw [show P z = ∑' C, R C z from (parabolicGreenClassRows_and_sum Γ r hr z).2]
  change (∫ z, W z * P z ∂μ) = ∑' C, ∫ z, row C z ∂μ
  simp_rw [hPoint]
  exact integral_tsum (fun C => (hRow C).aestronglyMeasurable) hAbs

end WP.V5.Spectral.SchulzeExact

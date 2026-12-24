import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Prod

/-! A change of one length coordinate can be proved fibre by fibre with
other coordinates held fixed, without differentiating any twist origin. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.BoundaryRelabelProposal

variable {X : Type*} [MeasurableSpace X]

/-- The actual Jacobian in a change of one real coordinate is its absolute
fibre derivative. No continuity or differentiability in the other
coordinates is needed. -/
theorem lintegral_fibrewise_change
    (μ : Measure X) (f d : X → ℝ → ℝ)
    (U V : Set (X × ℝ)) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hImage : (fun p : X × ℝ => (p.1,f p.1 p.2)) '' U = V)
    (hF : Measurable (fun p : X × ℝ => (p.1,f p.1 p.2)))
    (hdM : Measurable (fun p : X × ℝ => d p.1 p.2))
    (hD : ∀ x t, (x,t) ∈ U →
      HasDerivWithinAt (f x) (d x t) (Prod.mk x ⁻¹' U) t)
    (hInj : ∀ x, InjOn (f x) (Prod.mk x ⁻¹' U))
    (φ : X × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ p in V, φ p ∂μ.prod volume) =
      ∫⁻ p in U, ENNReal.ofReal |d p.1 p.2| * φ (p.1,f p.1 p.2) ∂μ.prod volume := by
  let g (p : X × ℝ) := ENNReal.ofReal |d p.1 p.2| * φ (p.1,f p.1 p.2)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hdM)).mul (hφ.comp hF)
  change (∫⁻ p in V, φ p ∂μ.prod volume) = ∫⁻ p in U, g p ∂μ.prod volume
  rw [← lintegral_indicator hV,← lintegral_indicator hU,
    lintegral_prod _ (hφ.indicator hV).aemeasurable,lintegral_prod _ (hg.indicator hU).aemeasurable]
  apply lintegral_congr
  intro x
  let A := Prod.mk x ⁻¹' U
  let B := Prod.mk x ⁻¹' V
  have hA : MeasurableSet A := measurable_prodMk_left hU
  have hB : MeasurableSet B := measurable_prodMk_left hV
  have hBegin : (fun y => V.indicator φ (x,y)) = B.indicator (fun y => φ (x,y)) := by
    funext y
    by_cases hy : (x,y) ∈ V
    · rw [indicator_of_mem hy,indicator_of_mem (show y ∈ B from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show y ∉ B from hy)]
  have hEnd : (fun y => U.indicator g (x,y)) = A.indicator (fun y => g (x,y)) := by
    funext y
    by_cases hy : (x,y) ∈ U
    · rw [indicator_of_mem hy,indicator_of_mem (show y ∈ A from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show y ∉ A from hy)]
  have hImg : f x '' A = B := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      change (x,f x t) ∈ V
      rw [← hImage]
      exact ⟨(x,t),ht,rfl⟩
    · intro hy
      have h : (x,y) ∈ (fun p : X × ℝ => (p.1,f p.1 p.2)) '' U := hImage.symm ▸ hy
      obtain ⟨⟨x',t⟩,ht,he⟩ := h
      have hx : x' = x := congrArg Prod.fst he
      subst x'
      exact ⟨t,ht,congrArg Prod.snd he⟩
  rw [hBegin,hEnd,lintegral_indicator hA,lintegral_indicator hB,← hImg]
  exact lintegral_image_eq_lintegral_abs_deriv_mul hA (hD x) (hInj x) (fun y => φ (x,y))

theorem map_fibrewise_coordinate_density
    (μ : Measure X) (f d : X → ℝ → ℝ)
    (U V : Set (X × ℝ)) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hImage : (fun p : X × ℝ => (p.1,f p.1 p.2)) '' U = V)
    (hF : Measurable (fun p : X × ℝ => (p.1,f p.1 p.2)))
    (hdM : Measurable (fun p : X × ℝ => d p.1 p.2))
    (hD : ∀ x t, (x,t) ∈ U →
      HasDerivWithinAt (f x) (d x t) (Prod.mk x ⁻¹' U) t)
    (hInj : ∀ x, InjOn (f x) (Prod.mk x ⁻¹' U)) :
    Measure.map (fun p : X × ℝ => (p.1,f p.1 p.2))
      (((μ.prod volume).restrict U).withDensity (fun p => ENNReal.ofReal |d p.1 p.2|)) =
        (μ.prod volume).restrict V := by
  let F : X × ℝ → X × ℝ := fun p => (p.1,f p.1 p.2)
  let w (p : X × ℝ) := ENNReal.ofReal |d p.1 p.2|
  apply Measure.ext
  intro s hs
  let φ := s.indicator (1 : X × ℝ → ℝ≥0∞)
  have hφ : Measurable φ := measurable_one.indicator hs
  have h := lintegral_fibrewise_change μ f d U V hU hV hImage hF hdM hD hInj φ hφ
  rw [Measure.map_apply hF hs,withDensity_apply _ (hF hs),
    ← lintegral_indicator (hF hs),← lintegral_indicator_one hs]
  rw [h]
  apply lintegral_congr
  intro p
  by_cases hp : F p ∈ s
  · have hp' : p ∈ F ⁻¹' s := hp
    change (F ⁻¹' s).indicator w p = w p * s.indicator 1 (F p)
    rw [indicator_of_mem hp',indicator_of_mem hp,Pi.one_apply,mul_one]
  · have hp' : p ∉ F ⁻¹' s := hp
    change (F ⁻¹' s).indicator w p = w p * s.indicator 1 (F p)
    rw [indicator_of_notMem hp',indicator_of_notMem hp,mul_zero]

/-- On a branch with a nonvanishing fibre derivative, the pushed-forward
ordinary Lebesgue densities are the reciprocal Jacobian in common
coordinates. This can be applied separately in both physical FN charts. -/
theorem map_fibrewise_reciprocal_coordinate_density
    (μ : Measure X) (f d : X → ℝ → ℝ)
    (U V : Set (X × ℝ)) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hImage : (fun p : X × ℝ => (p.1,f p.1 p.2)) '' U = V)
    (hF : Measurable (fun p : X × ℝ => (p.1,f p.1 p.2)))
    (hdM : Measurable (fun p : X × ℝ => d p.1 p.2))
    (hD : ∀ x t, (x,t) ∈ U →
      HasDerivWithinAt (f x) (d x t) (Prod.mk x ⁻¹' U) t)
    (hInj : ∀ x, InjOn (f x) (Prod.mk x ⁻¹' U))
    (J : X × ℝ → ℝ≥0∞) (hJM : Measurable J)
    (hJ : ∀ p ∈ U, J (p.1,f p.1 p.2) = ENNReal.ofReal |d p.1 p.2|)
    (hNZ : ∀ p ∈ U, d p.1 p.2 ≠ 0) :
    Measure.map (fun p : X × ℝ => (p.1,f p.1 p.2)) ((μ.prod volume).restrict U) =
      ((μ.prod volume).restrict V).withDensity (fun p => (J p)⁻¹) := by
  let F : X × ℝ → X × ℝ := fun p => (p.1,f p.1 p.2)
  let w (p : X × ℝ) := (J p)⁻¹
  apply Measure.ext
  intro s hs
  let φ := s.indicator w
  have hφ : Measurable φ := hJM.inv.indicator hs
  have h := lintegral_fibrewise_change μ f d U V hU hV hImage hF hdM hD hInj φ hφ
  rw [Measure.map_apply hF hs,← lintegral_indicator_one (hF hs),withDensity_apply _ hs,
    ← lintegral_indicator hs]
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ.prod volume) hU] with p hp
  change (F ⁻¹' s).indicator 1 p = ENNReal.ofReal |d p.1 p.2| * s.indicator w (F p)
  by_cases hz : F p ∈ s
  · have hz' : p ∈ F ⁻¹' s := hz
    rw [indicator_of_mem hz',indicator_of_mem hz,Pi.one_apply]
    change 1 = ENNReal.ofReal |d p.1 p.2| * (J (F p))⁻¹
    rw [hJ p hp,ENNReal.mul_inv_cancel]
    · exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hNZ p hp))).ne'
    · exact ENNReal.ofReal_ne_top
  · have hz' : p ∉ F ⁻¹' s := hz
    rw [indicator_of_notMem hz',indicator_of_notMem hz,mul_zero]

#print axioms lintegral_fibrewise_change
#print axioms map_fibrewise_coordinate_density
#print axioms map_fibrewise_reciprocal_coordinate_density

end WP.V5.BoundaryRelabelProposal

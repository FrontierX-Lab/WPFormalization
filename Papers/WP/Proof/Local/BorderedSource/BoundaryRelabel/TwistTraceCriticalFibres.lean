import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledAxialReciprocity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FibrewiseCoordinateVolume
import Papers.WP.Proof.Geometry.TwoEndpointStabilizer

/-! The exponential trace in a reduced one- or two-crossing word has at
most one critical twist in each actual real twist fibre. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicThin (commute_diagonal_matrices)
open WP.Geometry.HyperbolicCollar (diagonal_val offDiagonal_zero_iff_of_signed_diagonal_mem)

private theorem exp_weights_eq_subsingleton (B C q : ℝ) (hq : q ≠ 0)
    (hBC : B ≠ 0 ∨ C ≠ 0) :
    {t : ℝ | B * Real.exp (q*t) = C * Real.exp (-(q*t))}.Subsingleton := by
  intro s hs t ht
  change B * Real.exp (q*s) = C * Real.exp (-(q*s)) at hs
  change B * Real.exp (q*t) = C * Real.exp (-(q*t)) at ht
  have hB : B ≠ 0 := by
    intro hB
    rw [hB,zero_mul] at hs
    have hC := (mul_eq_zero.mp hs.symm).resolve_right (Real.exp_ne_zero _)
    exact hBC.elim (fun h => h hB) (fun h => h hC)
  have hSquare {v : ℝ} (hv : B * Real.exp (q*v) = C * Real.exp (-(q*v))) :
      B * Real.exp (q*v+q*v) = C := by
    rw [Real.exp_add,← mul_assoc,hv,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have he := mul_left_cancel₀ hB ((hSquare hs).trans (hSquare ht).symm)
  have hv := Real.exp_injective he
  apply mul_left_cancel₀ hq
  linarith

/-- A physical nonseparating logarithmic trace curve is an exponential
pair with nonzero coefficients as soon as its base word is hyperbolic. -/
theorem nonseparating_trace_critical_fibre_subsingleton (B C : ℝ)
    (hBC : B+C ≠ 0) :
    {t : ℝ | deriv (fun x : ℝ => B*Real.exp (x/2) + C*Real.exp (-x/2)) t = 0}.Subsingleton := by
  have hNonzero : B ≠ 0 ∨ C ≠ 0 := by
    by_contra h
    push Not at h
    exact hBC (by rw [h.1,h.2,add_zero])
  have hSubset : {t : ℝ | deriv (fun x : ℝ => B*Real.exp (x/2) + C*Real.exp (-x/2)) t = 0} ⊆
      {t : ℝ | B*Real.exp ((1/2)*t) = C*Real.exp (-((1/2)*t))} := by
    intro t ht
    have hP : HasDerivAt (fun x : ℝ => x/2) (1/2) t := (hasDerivAt_id t).div_const 2
    have hN : HasDerivAt (fun x : ℝ => -x/2) (-1/2) t := (hasDerivAt_id t).neg.div_const 2
    have hd := (hP.exp.const_mul B).add (hN.exp.const_mul C)
    change HasDerivAt (fun x : ℝ => B*Real.exp (x/2) + C*Real.exp (-x/2)) _ t at hd
    change deriv (fun x : ℝ => B*Real.exp (x/2) + C*Real.exp (-x/2)) t = 0 at ht
    rw [hd.deriv] at ht
    change B*Real.exp ((1/2)*t) = C*Real.exp (-((1/2)*t))
    rw [show (1/2)*t=t/2 by ring,show -(t/2) = -t/2 by ring]
    linarith only [ht]
  exact fun _ hs _ ht => exp_weights_eq_subsingleton B C (1/2) (by norm_num) hNonzero
    (hSubset hs) (hSubset ht)

/-- The actual separating trace has at most one critical twist provided
its two opposite crossing coefficients do not both vanish. -/
theorem twice_crossing_trace_critical_fibre_subsingleton (U V : SL(2,ℝ))
    (h : U 1 0 * V 0 1 ≠ 0 ∨ U 0 1 * V 1 0 ≠ 0) :
    {t : ℝ | deriv (fun x : ℝ =>
      Matrix.trace (U*diagonal x*V*(diagonal x)⁻¹ : SL(2,ℝ)).val) t = 0}.Subsingleton := by
  let B := U 1 0 * V 0 1
  let C := U 0 1 * V 1 0
  let A := U 0 0 * V 0 0 + U 1 1 * V 1 1
  have hSubset : {t : ℝ | deriv (fun x : ℝ => Matrix.trace (U*diagonal x*V*(diagonal x)⁻¹ :
      SL(2,ℝ)).val) t = 0} ⊆ {t : ℝ | B*Real.exp (1*t) = C*Real.exp (-(1*t))} := by
    intro t ht
    have hF : (fun x : ℝ => Matrix.trace (U*diagonal x*V*(diagonal x)⁻¹ : SL(2,ℝ)).val) =
        (fun x : ℝ => A + Real.exp (-x)*C + Real.exp x*B) :=
      funext (trace_twiceCrossingHolonomy U V)
    have hN : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have hd := ((hasDerivAt_const t A).add (hN.exp.mul_const C)).add ((Real.hasDerivAt_exp t).mul_const B)
    change HasDerivAt (fun x : ℝ => A + Real.exp (-x)*C + Real.exp x*B) _ t at hd
    change deriv (fun x : ℝ => Matrix.trace (U*diagonal x*V*(diagonal x)⁻¹ : SL(2,ℝ)).val) t = 0 at ht
    rw [hF,hd.deriv] at ht
    change B*Real.exp (1*t) = C*Real.exp (-(1*t))
    rw [one_mul]
    nlinarith only [ht]
  exact fun _ hs _ ht => exp_weights_eq_subsingleton B C 1 one_ne_zero h (hSubset hs) (hSubset ht)

/-- In a genuine discrete group, a reduced crossing word's factors
outside the axial centralizer have both off-diagonal entries nonzero.
Thus the exceptional real twist in the two-crossing formula is null. -/
theorem twice_crossing_trace_critical_fibre_subsingleton_of_discrete_reduced
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] (L : ℝ) (hL : L ≠ 0)
    (hAxis : diagonal L ∈ Γ ∨ -diagonal L ∈ Γ)
    (U V : SL(2,ℝ)) (hU : U ∈ Γ ∨ -U ∈ Γ) (hV : V ∈ Γ ∨ -V ∈ Γ)
    (hUc : ¬ Commute (diagonal L) U) (hVc : ¬ Commute (diagonal L) V) :
    {t : ℝ | deriv (fun x : ℝ =>
      Matrix.trace (U*diagonal x*V*(diagonal x)⁻¹ : SL(2,ℝ)).val) t = 0}.Subsingleton := by
  have hDiag : diagonal L 0 1 = 0 ∧ diagonal L 1 0 = 0 := by simp [diagonal_val]
  have hOff (W : SL(2,ℝ)) (hW : W ∈ Γ ∨ -W ∈ Γ)
      (hWc : ¬ Commute (diagonal L) W) : W 0 1 ≠ 0 ∧ W 1 0 ≠ 0 := by
    have hIff := offDiagonal_zero_iff_of_signed_diagonal_mem Γ L hL hAxis W hW
    exact ⟨fun h => hWc (commute_diagonal_matrices _ _ hDiag ⟨h,hIff.mp h⟩),
      fun h => hWc (commute_diagonal_matrices _ _ hDiag ⟨hIff.mpr h,h⟩)⟩
  exact twice_crossing_trace_critical_fibre_subsingleton U V
    (Or.inl (mul_ne_zero (hOff U hU hUc).2 (hOff V hV hVc).1))

open WP.Geometry.HyperbolicModel.Axial.Classification

/-- The true hyperbolic length along a reduced twice-crossing word is C¹
in the physical twist and has at most one critical point. -/
theorem twice_crossing_length_fibre_regular (U V : SL(2,ℝ))
    (hHyp : ∀ t : ℝ, 2 < |Matrix.trace ((U * diagonal t * V * (diagonal t)⁻¹)).val|)
    (hReduced : U 1 0 * V 0 1 ≠ 0 ∨ U 0 1 * V 1 0 ≠ 0) :
    ∃ d : ℝ → ℝ, (∀ t, HasDerivAt (fun u : ℝ => translationLength ((U * diagonal u * V * (diagonal u)⁻¹))) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  let tr (t : ℝ) := Matrix.trace ((U * diagonal t * V * (diagonal t)⁻¹)).val
  let A := U 0 0 * V 0 0 + U 1 1 * V 1 1
  let B := U 1 0 * V 0 1
  let C := U 0 1 * V 1 0
  let dTr (t : ℝ) := Real.exp t*B - Real.exp (-t)*C
  have hTr : tr = (fun t : ℝ => A + Real.exp (-t)*C + Real.exp t*B) :=
    funext (trace_twiceCrossingHolonomy U V)
  have hDerivTr (t : ℝ) : HasDerivAt tr (dTr t) t := by
    rw [hTr]
    have hN : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have hd := ((hasDerivAt_const t A).add (hN.exp.mul_const C)).add ((Real.hasDerivAt_exp t).mul_const B)
    convert hd using 1
    dsimp only [dTr]
    ring
  have hTrC : Continuous tr := continuous_iff_continuousAt.mpr (fun t => (hDerivTr t).continuousAt)
  have hdTr : Continuous dTr := by dsimp only [dTr]; fun_prop
  have nonzeroTr (t : ℝ) : tr t ≠ 0 := by
    have hh := hHyp t
    change 2 < |tr t| at hh
    intro h
    norm_num [h] at hh
  have hAr (t : ℝ) : 1 < |tr t|/2 := by
    have hh : 2 < |tr t| := hHyp t
    linarith
  let R (t : ℝ) := Real.sqrt ((|tr t|/2)^2-1)
  have hR (t : ℝ) : 0 < R t := by
    apply Real.sqrt_pos.2
    nlinarith only [hAr t,sq_nonneg (|tr t|/2-1)]
  have hRC : Continuous R :=
    (((hTrC.abs.div_const 2).pow 2).sub continuous_const).sqrt
  let d (t : ℝ) := (tr t / |tr t|) * dTr t / R t
  have hd : Continuous d := by
    unfold d
    exact (((hTrC.div hTrC.abs (fun x => abs_ne_zero.mpr (nonzeroTr x))).mul hdTr).div
      hRC (fun x => (hR x).ne'))
  have hLen : (fun t : ℝ => translationLength ((U * diagonal t * V * (diagonal t)⁻¹))) =
      (fun t : ℝ => 2 * Real.arcosh (|tr t|/2)) :=
    funext (fun t => translationLength_eq_arcosh _ (hHyp t))
  have hSign (t : ℝ) : (SignType.sign (tr t) : ℝ) = tr t / |tr t| := by
    rcases lt_or_gt_of_ne (nonzeroTr t) with h | h
    · rw [sign_neg h,abs_of_neg h,div_neg,div_self h.ne]
      rfl
    · rw [sign_pos h,abs_of_pos h,div_self h.ne']
      rfl
  refine ⟨d,fun t => ?_,hd,?_⟩
  · rw [hLen]
    have hAbs := (hasDerivAt_abs (nonzeroTr t)).comp t (hDerivTr t)
    have hProfile := ((Real.hasDerivAt_arcosh (hAr t)).comp t (hAbs.div_const 2)).const_mul 2
    rw [hSign] at hProfile
    convert hProfile using 1 <;> first | rfl | ring
  · have hTrCrit := twice_crossing_trace_critical_fibre_subsingleton U V hReduced
    have hSub : {t : ℝ | d t = 0} ⊆ {t : ℝ | deriv tr t = 0} := by
      intro t ht
      change d t = 0 at ht
      change deriv tr t = 0
      rw [(hDerivTr t).deriv]
      unfold d at ht
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right (hR t).ne')).resolve_left
        (div_ne_zero (nonzeroTr t) (abs_ne_zero.mpr (nonzeroTr t)))
    exact fun _ h₀ _ h₁ => hTrCrit (hSub h₀) (hSub h₁)

/-- Removing at most one exceptional real twist in each measurable
coordinate fibre removes a product Lebesgue-null set. -/
theorem productMeasure_null_of_subsingleton_real_fibres
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set (X × ℝ))
    (hS : MeasurableSet S) (h : ∀ x, (Prod.mk x ⁻¹' S).Subsingleton) :
    (μ.prod volume) S = 0 := by
  rw [Measure.prod_apply hS,← lintegral_zero]
  apply lintegral_congr
  intro x
  exact (h x).countable.measure_zero volume

#print axioms nonseparating_trace_critical_fibre_subsingleton
#print axioms twice_crossing_trace_critical_fibre_subsingleton_of_discrete_reduced
#print axioms twice_crossing_length_fibre_regular
#print axioms productMeasure_null_of_subsingleton_real_fibres

end WP.V5.BoundaryRelabelProposal

import Papers.WP.Proof.Geometry.ActualShortCollarSelection.PeriodBuffer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RegularizationCore
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification Axial.Uniqueness Axial.PrimitiveRoots
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Stage1.FermiCollar Set Metric
open scoped UpperHalfPlane MatrixGroups

lemma small_delta_circumference_bound : 2 * Real.sinh (collarDelta/2) < 6*collarB := by
  have h := sinh_half_le_length collarDelta_positive collarDelta_lt_half.le
  have hdb := collarDelta_lt_b
  have hb := collarB_positive
  linarith

/-- A small original class displacement forces the point into the
ACTUAL closed six-b physical buffer of that SAME canonical class. -/
theorem class_small_displacement_subset_buffer (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (c : Classes.Primitive Γ) :
    classDisplacementImage Γ c collarDelta ⊆ classBufferedRegion Γ c := by
  rintro _ ⟨x,hx,rfl⟩
  let A : SL(2,ℝ) := classDeck Γ c
  have hA : 2 < |Matrix.trace A.val| := classDeck_hyperbolic Γ c
  let ell := translationLength A
  have hell : 0 < ell := translationLength_pos A hA
  let P := conjugator A hA
  let e := physicalFermiHomeomorph ell hell.ne'
  let p : ℝ × ℝ := e.symm (P⁻¹ • x)
  have hpoint : P • fermiPoint p.1 (ell*p.2) = x := by
    change P • e p = x
    rw [e.apply_symm_apply,smul_inv_smul]
  have hd : dist (fermiPoint p.1 (ell*p.2))
      (diagonal ell • fermiPoint p.1 (ell*p.2)) ≤ collarDelta := by
    change dist x (A • x) ≤ collarDelta at hx
    rw [←hpoint,displacement_via_conjugator A hA,inv_smul_smul,
      ←translationLength_eq_traceLength A hA] at hx
    exact hx
  have hcosh : Real.cosh (dist (fermiPoint p.1 (ell*p.2))
      (diagonal ell • fermiPoint p.1 (ell*p.2))) ≤ Real.cosh collarDelta :=
    Real.cosh_le_cosh.mpr (by
      simpa only [abs_of_nonneg dist_nonneg,abs_of_pos collarDelta_positive] using hd)
  have hdouble : Real.cosh collarDelta = 1+2*(Real.sinh (collarDelta/2))^2 := by
    have h := Real.cosh_two_mul (collarDelta/2)
    rw [show 2*(collarDelta/2)=collarDelta by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (collarDelta/2)]
  rw [fermi_diagonal_cosh_displacement,hdouble] at hcosh
  have hv0 : 0 ≤ Real.sinh (ell/2)*Real.cosh p.1 := by
    positivity [Real.sinh_pos_iff.mpr (half_pos hell),Real.cosh_pos p.1]
  have hd0 : 0 ≤ Real.sinh (collarDelta/2) :=
    (Real.sinh_pos_iff.mpr (half_pos collarDelta_positive)).le
  have hv : Real.sinh (ell/2)*Real.cosh p.1 ≤ Real.sinh (collarDelta/2) := by
    apply (sq_le_sq₀ hv0 hd0).mp
    nlinarith [hcosh]
  have hhalf : ell/2 ≤ Real.sinh (ell/2) := Real.self_le_sinh_iff.mpr (half_pos hell).le
  have hmul := mul_le_mul_of_nonneg_right hhalf (Real.cosh_pos p.1).le
  have hf : oldFermiDensity ell p.1 ≤ 6*collarB := by
    unfold oldFermiDensity
    have hbound := small_delta_circumference_bound
    linarith
  refine ⟨p,hf,?_⟩
  change OrbitSurface.projection Γ (P • fermiPoint p.1 (ell*p.2)) = _
  rw [hpoint]

/-- Every original hyperbolic small mover is assigned by its TRUE
primitive root to a complete original short class and its genuine buffer.
Neither connected-complement nor a guessed geometric carrier is used. -/
theorem original_hyperbolic_small_covered (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma:SL(2,ℝ)).val|) (z : ℍ)
    (hz : dist z ((gamma:SL(2,ℝ)) • z) < collarDelta) :
    ∃ c : Classes.Primitive Γ, Classes.length Γ c ≤ collarDelta ∧
      OrbitSurface.projection Γ z ∈ classBufferedRegion Γ c := by
  obtain ⟨beta,m,hm,hprim,hbeta,hroot,_hlen⟩ := exists_primitive_root Γ gamma hgamma
  have hsmall : dist z ((beta:SL(2,ℝ)) • z) < collarDelta := by
    have hd := hyperbolic_displacement_le_pow (beta:SL(2,ℝ)) hbeta m hm z
    rw [hroot,Subgroup.coe_pow] at hz
    exact hd.trans_lt hz
  let u := primitiveAxis Γ beta hbeta hprim
  let c := Classes.classOf Γ u
  have hclen : Classes.length Γ c = translationLength (beta:SL(2,ℝ)) := by
    rw [Classes.length_classOf]
    rfl
  refine ⟨c,?_,?_⟩
  · rw [hclen]
    exact (translationLength_le_displacement (beta:SL(2,ℝ)) z).trans hsmall.le
  · have hp : OrbitSurface.projection Γ z ∈ classDisplacementImage Γ c collarDelta := by
      rw [classDisplacementImage_classOf Γ u beta rfl collarDelta]
      exact ⟨z,hsmall.le,rfl⟩
    exact class_small_displacement_subset_buffer Γ c hp
end WP.V5.Spectral.RegularizationCore

import Papers.WP.Proof.Local.GenuineCutModuli.PlaneCuffOrientation
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy
import Mathlib.Topology.Order.IntermediateValue

/-! The two real signs are compared in the actual oriented SL frames,
including distinct original periods and a free real phase origin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.Topology.FreePuncturedWinding

open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

/-- For an oriented plane homeomorphism preserving the vertical line,
its real line direction determines the transverse side signs. -/
theorem plane_cuff_axis_direction_controls_side (H : ℂ ≃ₜ ℂ)
    (I₀ : unitInterval → ℂ ≃ₜ ℂ)
    (hI : Continuous fun p : unitInterval × ℂ => I₀ p.1 p.2)
    (hStart : I₀ 0 = Homeomorph.refl ℂ) (hEnd : I₀ 1 = H)
    (a : ℝ) (ha : a = 1 ∨ a = -1) (θ : ℝ → ℝ)
    (hθ : Surjective θ) (hθ₀ : θ 0 = 0)
    (hDirection : ∀ t : ℝ, t ≠ 0 → 0 < a*t*θ t)
    (hAxis : ∀ t : ℝ, H ⟨0,t⟩ = ⟨0,θ t⟩) :
    ∀ z : ℂ, z.re ≠ 0 → 0 < a * z.re * (H z).re := by
  have hZero : H 0 = 0 := by
    have hZ : (⟨0,0⟩ : ℂ) = 0 := Complex.ext rfl rfl
    simpa only [hθ₀,hZ] using hAxis 0
  have hOff (z : ℂ) (hz : z.re ≠ 0) : (H z).re ≠ 0 := by
    intro h
    obtain ⟨t,ht⟩ := hθ (H z).im
    have hEq : H ⟨0,t⟩ = H z := by rw [hAxis,ht]; exact Complex.ext h.symm rfl
    exact hz ((congrArg Complex.re (H.injective hEq)).symm)
  let R : Set ℂ := {z | 0 < z.re}
  let L : Set ℂ := {z | z.re < 0}
  have hR : IsPreconnected R := (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
  have hL : IsPreconnected L := (convex_halfSpace_lt Complex.reCLM.isLinear 0).isPreconnected
  have hPlus : (1 : ℂ) ∈ R := by change 0 < (1 : ℂ).re; norm_num
  have hMinus : (-1 : ℂ) ∈ L := by change (-1 : ℂ).re < 0; norm_num
  have hC : Continuous (fun z => (H z).re) := Complex.continuous_re.comp H.continuous
  have hSameR (z : ℂ) (hz : z ∈ R) :
      (0 < (H 1).re ∧ 0 < (H z).re) ∨ ((H 1).re < 0 ∧ (H z).re < 0) :=
    same_strict_sign hR _ hC.continuousOn (fun x h => hOff x (show 0 < x.re from h).ne') 1 z hPlus hz
  have hSameL (z : ℂ) (hz : z ∈ L) :
      (0 < (H (-1)).re ∧ 0 < (H z).re) ∨ ((H (-1)).re < 0 ∧ (H z).re < 0) :=
    same_strict_sign hL _ hC.continuousOn (fun x h => hOff x (show x.re < 0 from h).ne) (-1) z hMinus hz
  let p : ℝ := (H 1).re
  let q : ℝ := (H (-1)).re
  have hp : p ≠ 0 := hOff 1 (by norm_num)
  have hq : q ≠ 0 := hOff (-1) (by norm_num)
  have hOpp : p * q < 0 := by
    by_contra hpq
    have hSame := mul_pos_iff.mp (lt_of_le_of_ne (le_of_not_gt hpq) (mul_ne_zero hp hq).symm)
    let z := H.symm (-(H 1))
    have hz : (H z).re = -p := by change (H (H.symm (-(H 1)))).re = _; simp [p]
    have hzOff : z.re ≠ 0 := by
      intro hz0
      have h := hAxis z.im
      rw [show (⟨0,z.im⟩ : ℂ) = z from Complex.ext hz0.symm rfl] at h
      have hh : (H z).re = 0 := congrArg Complex.re h
      rw [hz] at hh
      exact (neg_ne_zero.mpr hp) hh
    rcases lt_or_gt_of_ne hzOff with hzr | hzr
    · rcases hSameL z hzr with hh | hh
      · rw [hz] at hh
        rcases hSame with h | h <;> linarith only [hh.1,hh.2,h.1,h.2]
      · rw [hz] at hh
        rcases hSame with h | h <;> linarith only [hh.1,hh.2,h.1,h.2]
    · rcases hSameR z hzr with hh | hh
      · rw [hz] at hh
        linarith only [hh.1,hh.2]
      · rw [hz] at hh
        linarith only [hh.1,hh.2]
  let e : ℝ := if 0 < p then 1 else -1
  have he : e = 1 ∨ e = -1 := by unfold e; split <;> simp
  have hRe (z : ℂ) (hz : z.re ≠ 0) : 0 < (e * z.re) * (H z).re := by
    rcases lt_or_gt_of_ne hz with hzr | hzr
    · rcases hSameL z hzr with hh | hh
      · have h := (mul_neg_iff.mp hOpp).resolve_left (fun h => h.2.not_gt hh.1)
        simp only [e,ite_eq_right h.1.not_gt,neg_one_mul]
        exact mul_pos (neg_pos.mpr hzr) hh.2
      · have h := (mul_neg_iff.mp hOpp).resolve_right (fun h => hh.1.not_gt h.2)
        simp only [e,ite_eq_left h.1,one_mul]
        exact mul_pos_of_neg_of_neg hzr hh.2
    · rcases hSameR z hzr with hh | hh
      · simp only [e,ite_eq_left (show 0 < p from hh.1),one_mul]
        exact mul_pos hzr hh.2
      · simp only [e,ite_eq_right (show ¬ 0 < p from hh.1.not_gt),neg_one_mul]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos hzr) hh.2
  have hIm (z : ℂ) (hz : z.re = 0) (hn : z.im ≠ 0) :
      0 < (a * z.im) * (H z).im := by
    have hZ : z = ⟨0,z.im⟩ := Complex.ext hz rfl
    rw [hZ,hAxis]
    exact hDirection _ hn
  have heq := plane_cuff_axis_sign_eq_of_isotopy H hZero I₀ hI hStart hEnd e a he ha hRe hIm
  intro z hz
  simpa only [heq] using hRe z hz
/-- Once a vertical line is carried onto itself by an oriented plane
homeomorphism, its affine slope decides the sign across the entire line. -/
theorem plane_cuff_affine_slope_controls_side (H : ℂ ≃ₜ ℂ)
    (I₀ : unitInterval → ℂ ≃ₜ ℂ)
    (hI : Continuous fun p : unitInterval × ℂ => I₀ p.1 p.2)
    (hStart : I₀ 0 = Homeomorph.refl ℂ) (hEnd : I₀ 1 = H)
    (a : ℝ) (ha : a ≠ 0)
    (hAxis : ∀ t : ℝ, H ⟨0,t⟩ = ⟨0,a*t⟩) :
    ∀ z : ℂ, z.re ≠ 0 → 0 < a * z.re * (H z).re := by
  let θ (t : ℝ) := a*t
  have hS : Surjective θ := fun x => ⟨x/a,mul_div_cancel₀ _ ha⟩
  rcases lt_or_gt_of_ne ha with hNeg | hPos
  · have hd (t : ℝ) (ht : t ≠ 0) : 0 < (-1 : ℝ)*t*θ t := by
      change 0 < (-1 : ℝ)*t*(a*t)
      rw [show (-1:ℝ)*t*(a*t) = (-a)*(t*t) by ring]
      exact mul_pos (neg_pos.mpr hNeg) (mul_self_pos.mpr ht)
    intro z hz
    have hh := plane_cuff_axis_direction_controls_side H I₀ hI hStart hEnd
      (-1) (Or.inr rfl) θ hS (mul_zero _) hd hAxis z hz
    have h := mul_pos (neg_pos.mpr hNeg) hh
    rwa [show (-a)*((-1)*z.re*(H z).re) = a*z.re*(H z).re by ring] at h
  · have hd (t : ℝ) (ht : t ≠ 0) : 0 < (1 : ℝ)*t*θ t := by
      change 0 < (1 : ℝ)*t*(a*t)
      rw [show (1:ℝ)*t*(a*t) = a*(t*t) by ring]
      exact mul_pos hPos (mul_self_pos.mpr ht)
    intro z hz
    have hh := plane_cuff_axis_direction_controls_side H I₀ hI hStart hEnd
      1 (Or.inl rfl) θ hS (mul_zero _) hd hAxis z hz
    simpa only [one_mul,mul_assoc] using mul_pos hPos hh

#print axioms plane_cuff_axis_direction_controls_side
#print axioms plane_cuff_affine_slope_controls_side

end WP.Topology.FreePuncturedWinding

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel Axial WP.Geometry.HyperbolicCusps
open WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Topology.FreePuncturedWinding

/-- In the two original Möbius frames, an actual oriented lift with
affine real axis parameter sends same transverse signs to same
transverse signs exactly when its signed physical slope is positive. -/
theorem original_plane_cuff_axis_direction_controls_side
    (P Q : SL(2, ℝ)) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (a : ℝ) (θ : ℝ → ℝ) (hθ : Surjective θ)
    (hDirection : (a = 1 ∧ StrictMono θ) ∨ (a = -1 ∧ StrictAnti θ))
    (hAxis : ∀ t : ℝ, F (P • Axial.axis t) = Q • Axial.axis (θ t)) :
    ∀ z : ℍ, (P⁻¹ • z).re ≠ 0 →
      0 < a * (P⁻¹ • z).re * (Q⁻¹ • F z).re := by
  obtain ⟨iF,hI0,hI1,hI,_⟩ := hF
  obtain ⟨J,hJ0,hJ1,hJ,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk P) : PSL2)
  obtain ⟨K,hK0,hK1,hK,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk Q⁻¹) : PSL2)
  let E : ℍ ≃ₜ ℂ := horizontalCoordinates.trans Complex.equivRealProdCLM.symm.toHomeomorph
  let N (t : unitInterval) := E.symm.trans (((J t).trans ((iF t).trans (K t))).trans E)
  let L (t : unitInterval) := (N t).trans (Homeomorph.subRight (N t 0))
  have hE (z : ℍ) : (E z).re = z.re := rfl
  have hEAxis (t : ℝ) : E (Axial.axis t) = ⟨0,t⟩ := by
    apply Complex.ext
    · change (Axial.axis t).re = 0
      simp [Axial.axis]
    · change Real.log (Axial.axis t).im = t
      simp [Axial.axis,Real.log_exp]
  have hN1 (z : ℍ) : N 1 (E z) = E (Q⁻¹ • F (P • z)) := by
    change E (K 1 (iF 1 (J 1 (E.symm (E z))))) = _
    rw [show J 1 = Homeomorph.smul ((QuotientGroup.mk P) : PSL2) from hJ1,
      show iF 1 = F from hI1,show K 1 = Homeomorph.smul ((QuotientGroup.mk Q⁻¹) : PSL2) from hK1,
      E.symm_apply_apply]
    rfl
  have hNaxis (t : ℝ) : N 1 ⟨0,t⟩ = ⟨0,θ t⟩ := by
    rw [← hEAxis t,hN1,hAxis,inv_smul_smul,hEAxis]
  have hNzero : N 1 0 = (⟨0,θ 0⟩ : ℂ) := by
    have hZ : (⟨0,0⟩ : ℂ) = 0 := Complex.ext rfl rfl
    simpa only [hZ] using hNaxis 0
  have hAxis' (t : ℝ) : L 1 ⟨0,t⟩ = ⟨0,θ t - θ 0⟩ := by
    change N 1 ⟨0,t⟩ - N 1 0 = _
    rw [hNaxis,hNzero]
    apply Complex.ext <;> simp
  have hL0 : L 0 = Homeomorph.refl ℂ := by
    apply Homeomorph.ext
    intro z
    change E (K 0 (iF 0 (J 0 (E.symm z)))) - E (K 0 (iF 0 (J 0 (E.symm 0)))) = z
    rw [show K 0 = Homeomorph.refl ℍ from hK0,show iF 0 = Homeomorph.refl ℍ from hI0,
      show J 0 = Homeomorph.refl ℍ from hJ0]
    simp
  have hCJ : Continuous fun p : unitInterval × ℂ => J p.1 (E.symm p.2) :=
    hJ.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))
  have hCI : Continuous fun p : unitInterval × ℂ => iF p.1 (J p.1 (E.symm p.2)) :=
    hI.comp (continuous_fst.prodMk hCJ)
  have hN : Continuous fun p : unitInterval × ℂ => N p.1 p.2 :=
    E.continuous.comp (hK.comp (continuous_fst.prodMk hCI))
  have hL : Continuous fun p : unitInterval × ℂ => L p.1 p.2 :=
    hN.sub (hN.comp (continuous_fst.prodMk continuous_const))
  have ha : a = 1 ∨ a = -1 := hDirection.imp And.left And.left
  have hS : Surjective (fun t : ℝ => θ t - θ 0) := by
    intro t
    obtain ⟨u,hu⟩ := hθ (t + θ 0)
    refine ⟨u,?_⟩
    change θ u - θ 0 = t
    rw [hu,add_sub_cancel_right]
  have hDir (t : ℝ) (ht : t ≠ 0) : 0 < a*t*(θ t - θ 0) := by
    rcases hDirection with ⟨rfl,hMono⟩ | ⟨rfl,hAnti⟩
    · rw [one_mul]
      rcases lt_or_gt_of_ne ht with ht | ht
      · exact mul_pos_of_neg_of_neg ht (sub_neg.mpr (hMono ht))
      · exact mul_pos ht (sub_pos.mpr (hMono ht))
    · rw [neg_one_mul]
      rcases lt_or_gt_of_ne ht with ht | ht
      · exact mul_pos (neg_pos.mpr ht) (sub_pos.mpr (hAnti ht))
      · exact mul_pos_of_neg_of_neg (neg_neg_of_pos ht) (sub_neg.mpr (hAnti ht))
  intro z hz
  have h := plane_cuff_axis_direction_controls_side (L 1) L hL hL0 rfl a ha
    (fun t => θ t - θ 0) hS (sub_self _) hDir hAxis'
    (E (P⁻¹ • z)) (by rwa [hE])
  change 0 < a * (E (P⁻¹ • z)).re * (N 1 (E (P⁻¹ • z)) - N 1 0).re at h
  rw [hN1,smul_inv_smul,hE,Complex.sub_re,hNzero,hE] at h
  simpa using h

#print axioms original_plane_cuff_axis_direction_controls_side

/-- In the two original Möbius frames, an actual oriented lift with
affine real axis parameter sends same transverse signs to same
transverse signs exactly when its signed physical slope is positive. -/
theorem original_plane_cuff_affine_slope_controls_side
    (P Q : SL(2, ℝ)) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (a b : ℝ) (ha : a ≠ 0)
    (hAxis : ∀ t : ℝ, F (P • Axial.axis t) = Q • Axial.axis (a*t+b)) :
    ∀ z : ℍ, (P⁻¹ • z).re ≠ 0 →
      0 < a * (P⁻¹ • z).re * (Q⁻¹ • F z).re := by
  let θ (t : ℝ) := a*t+b
  have hS : Surjective θ := by
    intro t
    refine ⟨(t-b)/a,?_⟩
    change a*((t-b)/a)+b = t
    rw [mul_div_cancel₀ _ ha,sub_add_cancel]
  rcases lt_or_gt_of_ne ha with hNeg | hPos
  · have hAnti : StrictAnti θ := fun x y h => add_lt_add_of_lt_of_le
      (mul_lt_mul_of_neg_left h hNeg) (le_refl b)
    intro z hz
    have h := original_plane_cuff_axis_direction_controls_side P Q F hF
      (-1) θ hS (Or.inr ⟨rfl,hAnti⟩) hAxis z hz
    have h' := mul_pos (neg_pos.mpr hNeg) h
    rwa [show (-a)*((-1)*(P⁻¹ • z).re*(Q⁻¹ • F z).re) =
      a*(P⁻¹ • z).re*(Q⁻¹ • F z).re by ring] at h'
  · have hMono : StrictMono θ := fun x y h => add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left h hPos) (le_refl b)
    intro z hz
    have h := original_plane_cuff_axis_direction_controls_side P Q F hF
      1 θ hS (Or.inl ⟨rfl,hMono⟩) hAxis z hz
    simpa only [one_mul,mul_assoc] using mul_pos hPos h

#print axioms original_plane_cuff_affine_slope_controls_side

end WP.V5.Local.MarkedReference

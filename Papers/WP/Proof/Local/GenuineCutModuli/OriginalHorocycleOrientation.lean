import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffOrientation
import Papers.WP.Proof.Geometry.HyperbolicParabolicDeformation

/-! The direction of an oriented comparison along an actual horizontal
horocycle controls the sign between the two actual cusp heights. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps Axial
open WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Topology.FreePuncturedWinding
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal)

local notation "u" r:max t:max => horizontal 1 (Real.exp r) (Real.exp_pos r) t

/-- In their actual original parabolic frames, a real horocycle and its
image have the same signed angular direction exactly when the two
adjacent depth signs match. -/
theorem original_plane_horocycle_direction_controls_depth
    (P Q : SL(2, ℝ)) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (r r' : ℝ)
    (a : ℝ) (ha : a = 1 ∨ a = -1) (θ : ℝ → ℝ) (hθ : Surjective θ)
    (hSign : ∀ t, t ≠ 0 → 0 < a*t*(θ t-θ 0))
    (hAxis : ∀ t : ℝ, F (P • u r t) = Q • u r' (θ t)) :
    ∀ z : ℍ, Real.log (P⁻¹ • z).im ≠ r →
      0 < a * (Real.log (P⁻¹ • z).im - r) * (Real.log (Q⁻¹ • F z).im - r') := by
  obtain ⟨iF,hI0,hI1,hI,_⟩ := hF
  obtain ⟨J,hJ0,hJ1,hJ,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk P) : PSL2)
  obtain ⟨K,hK0,hK1,hK,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk Q⁻¹) : PSL2)
  let E₀ : ℍ ≃ₜ ℂ := horizontalCoordinates.trans Complex.equivRealProdCLM.symm.toHomeomorph
  let E := E₀.trans ((Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero).trans (Homeomorph.addRight (r : ℂ)))
  let N (t : unitInterval) := E.symm.trans (((J t).trans ((iF t).trans (K t))).trans E)
  let L (t : unitInterval) := (N t).trans (Homeomorph.subRight (N t 0))
  have hE (z : ℍ) : E z = ⟨r - Real.log z.im,z.re⟩ := by
    change Complex.I * (⟨z.re, Real.log z.im⟩ : ℂ) + r = _
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,sub_eq_add_neg,add_comm]
  have hEAxis (s t : ℝ) : E (u s t) = ⟨r-s,t⟩ := by
    rw [hE]
    apply Complex.ext <;> simp [horizontal,Real.log_exp]
  have hN1 (z : ℍ) : N 1 (E z) = E (Q⁻¹ • F (P • z)) := by
    change E (K 1 (iF 1 (J 1 (E.symm (E z))))) = _
    rw [show J 1 = Homeomorph.smul ((QuotientGroup.mk P) : PSL2) from hJ1,
      show iF 1 = F from hI1,show K 1 = Homeomorph.smul ((QuotientGroup.mk Q⁻¹) : PSL2) from hK1,
      E.symm_apply_apply]
    rfl
  have hNaxis (t : ℝ) : N 1 ⟨0,t⟩ = ⟨r-r',θ t⟩ := by
    have hAt : E (u r t) = ⟨0,t⟩ := by simpa only [sub_self] using hEAxis r t
    rw [← hAt,hN1,hAxis,inv_smul_smul,hEAxis]
  have hNzero : N 1 0 = (⟨r-r',θ 0⟩ : ℂ) := by
    have hZ : (⟨0,0⟩ : ℂ) = 0 := Complex.ext rfl rfl
    simpa only [hZ] using hNaxis 0
  have hAxis' (t : ℝ) : L 1 ⟨0,t⟩ = ⟨0,θ t-θ 0⟩ := by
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
  have hθ' : Surjective (fun t => θ t - θ 0) := by
    intro v
    obtain ⟨t,ht⟩ := hθ (v+θ 0)
    refine ⟨t,?_⟩
    change θ t - θ 0 = v
    rw [ht,add_sub_cancel_right]
  intro z hz
  have hInput : (E (P⁻¹ • z)).re ≠ 0 := by
    rw [hE]
    exact sub_ne_zero.mpr hz.symm
  have h := plane_cuff_axis_direction_controls_side (L 1) L hL hL0 rfl a ha
    (fun t => θ t-θ 0) hθ' (sub_self _) hSign hAxis' (E (P⁻¹ • z)) hInput
  change 0 < a * (E (P⁻¹ • z)).re * (N 1 (E (P⁻¹ • z)) - N 1 0).re at h
  rw [hN1,smul_inv_smul,hE,Complex.sub_re,hNzero,hE] at h
  have hAlg : a * (r - Real.log (P⁻¹ • z).im) * ((r - Real.log (Q⁻¹ • F z).im) - (r-r')) =
      a * (Real.log (P⁻¹ • z).im - r) * (Real.log (Q⁻¹ • F z).im - r') := by ring
  exact hAlg ▸ h

end WP.V5.Local.MarkedReference

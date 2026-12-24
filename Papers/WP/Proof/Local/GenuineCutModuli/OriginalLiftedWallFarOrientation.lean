import Papers.WP.Proof.Local.GenuineCutModuli.PeriodicPlaneOrientation
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy

/-! The signed deck conjugacy determines the deep shore of an actual
oriented lift in Fermi coordinates, even when it bends the wall. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.Topology.FreePuncturedWinding

/-- The transverse signs can be stated in the original uncentred chart.
The inverse periodic estimate excludes a finite target strip. -/
theorem periodic_plane_transverse_sign_unbased (H : ℂ ≃ₜ ℂ)
    (I₀ : unitInterval → ℂ ≃ₜ ℂ) (hI : Continuous fun p : unitInterval × ℂ => I₀ p.1 p.2)
    (hStart : I₀ 0 = Homeomorph.refl ℂ) (hEnd : I₀ 1 = H)
    (L B : ℝ) (hL : 0 < L) (hB : B ≠ 0)
    (hP : ∀ z, H (planeVerticalTranslation L z) = planeVerticalTranslation B (H z)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < |z.re| → 0 < (B*z.re)*(H z).re := by
  let J (t : unitInterval) := (I₀ t).trans (Homeomorph.subRight (I₀ t 0))
  let K := H.trans (Homeomorph.subRight (H 0))
  have hJc : Continuous (fun p : unitInterval × ℂ => J p.1 p.2) := by
    change Continuous (fun p : unitInterval × ℂ => I₀ p.1 p.2 - I₀ p.1 0)
    exact hI.sub (hI.comp (continuous_fst.prodMk continuous_const))
  have hJ₀ : J 0 = Homeomorph.refl ℂ := by ext z; simp [J,hStart]
  have hJ₁ : J 1 = K := by simp [J,K,hEnd]
  have hK₀ : K 0 = 0 := sub_self _
  have hKP (z : ℂ) : K (planeVerticalTranslation L z) = planeVerticalTranslation B (K z) := by
    change H (planeVerticalTranslation L z) - H 0 = planeVerticalTranslation B (H z - H 0)
    rw [hP]
    apply Complex.ext
    · rfl
    · change (H z).im+B-(H 0).im = (H z).im-(H 0).im+B
      ring
  obtain ⟨R,hR,hSign⟩ := periodic_plane_transverse_sign_of_isotopy K hK₀ J hJc hJ₀ hJ₁ L B hL hB hKP
  have hInv (z : ℂ) : H.symm (planeVerticalTranslation B z) =
      planeVerticalTranslation L (H.symm z) := by
    apply H.injective
    rw [hP,H.apply_symm_apply,H.apply_symm_apply]
  have hInvP (x : ℝ) : Periodic (fun y : ℝ => (H.symm ⟨x,y⟩).re) |B| := by
    have hp : Periodic (fun y : ℝ => (H.symm ⟨x,y⟩).re) B := by
      intro y
      have h := congrArg Complex.re (hInv ⟨x,y⟩)
      exact h
    by_cases hb : 0 ≤ B
    · simpa only [abs_of_nonneg hb] using hp
    · simpa only [abs_of_neg (lt_of_not_ge hb)] using hp.neg
  let a := (H 0).re
  obtain ⟨C,hC⟩ := abs_le_on_plane_periodic_strip (fun z => (H.symm z).re)
    (Complex.continuous_re.comp H.symm.continuous) |B| (abs_pos.mpr hB) hInvP (-|a|) |a|
  refine ⟨max R C,lt_of_lt_of_le hR (le_max_left _ _),fun z hz => ?_⟩
  have hOut : |a| < |(H z).re| := by
    by_contra! hn
    have hc := hC (H z) (abs_le.mp hn)
    rw [H.symm_apply_apply] at hc
    exact (not_lt_of_ge (hc.trans (le_max_right _ _))) hz
  have h := hSign z (lt_of_le_of_lt (le_max_left _ _) hz)
  change 0 < (B*z.re)*((H z).re - a) at h
  rcases mul_pos_iff.mp h with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · apply mul_pos hp
    rcases lt_abs.mp hOut with ht | ht
    · exact lt_of_le_of_lt (abs_nonneg _) ht
    · linarith only [ht,hq,neg_le_abs a]
  · apply mul_pos_of_neg_of_neg hp
    rcases lt_abs.mp hOut with ht | ht
    · linarith only [ht,hq,le_abs_self a]
    · linarith only [ht,abs_nonneg a]

end WP.Topology.FreePuncturedWinding

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Topology.FreePuncturedWinding

/-- The complete physical Fermi chart, with transverse real coordinate
and longitudinal imaginary coordinate. -/
def physicalFermiPlane : ℍ ≃ₜ ℂ :=
  fermiChart.trans Complex.equivRealProdCLM.symm.toHomeomorph

/-- The original positive homothety is the exact vertical translation
in the complete physical Fermi chart. -/
theorem physicalFermiPlane_dilation (t : ℝ) (z : ℍ) :
    physicalFermiPlane ((⟨Real.exp t,Real.exp_pos t⟩ : {x : ℝ // 0 < x}) • z) =
      planeVerticalTranslation t (physicalFermiPlane z) := by
  let c := fermiCoordinates z
  change physicalFermiPlane ((⟨Real.exp t,Real.exp_pos t⟩ : {x : ℝ // 0 < x}) • z) =
    (⟨c.1,c.2+t⟩ : ℂ)
  rw [← fermiPoint_coordinates z,← fermiPoint_shift]
  have h := fermiCoordinates_point c.1 (c.2+t)
  exact congrArg Complex.equivRealProdCLM.symm h

/-- An original oriented plane marking which transports a genuine axial
period has the required deep signed shores in the two original frames. -/
theorem original_periodic_fermi_deep_shore_sign
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (P Q : SL(2,ℝ))
    (L B : ℝ) (hL : 0 < L) (hB : B ≠ 0)
    (hPeriod : ∀ z : ℍ,
      F (P • ((⟨Real.exp L,Real.exp_pos L⟩ : {x : ℝ // 0 < x}) • z)) =
        Q • ((⟨Real.exp B,Real.exp_pos B⟩ : {x : ℝ // 0 < x}) • (Q⁻¹ • F (P • z)))) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, R < |(fermiCoordinates (P⁻¹ • z)).1| →
      0 < (B*(fermiCoordinates (P⁻¹ • z)).1)*(fermiCoordinates (Q⁻¹ • F z)).1 := by
  obtain ⟨iF,hI₀,hI₁,hI,_⟩ := hF
  obtain ⟨J,hJ₀,hJ₁,hJ,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk P) : PSL2)
  obtain ⟨K,hK₀,hK₁,hK,_⟩ := psl_smul_isotopicToIdentity ((QuotientGroup.mk Q⁻¹) : PSL2)
  let E := physicalFermiPlane
  let N (t : unitInterval) := E.symm.trans (((J t).trans ((iF t).trans (K t))).trans E)
  let H := N 1
  have hN₀ : N 0 = Homeomorph.refl ℂ := by
    apply Homeomorph.ext
    intro z
    change E (K 0 (iF 0 (J 0 (E.symm z)))) = z
    rw [show J 0 = Homeomorph.refl ℍ from hJ₀,show iF 0 = Homeomorph.refl ℍ from hI₀,
      show K 0 = Homeomorph.refl ℍ from hK₀]
    simp
  have hN₁ (z : ℍ) : H (E z) = E (Q⁻¹ • F (P • z)) := by
    change E (K 1 (iF 1 (J 1 (E.symm (E z))))) = _
    rw [show K 1 = Homeomorph.smul ((QuotientGroup.mk Q⁻¹) : PSL2) from hK₁,
      show iF 1 = F from hI₁,show J 1 = Homeomorph.smul ((QuotientGroup.mk P) : PSL2) from hJ₁,
      E.symm_apply_apply]
    rfl
  have hCJ : Continuous fun p : unitInterval × ℂ => J p.1 (E.symm p.2) :=
    hJ.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))
  have hCI : Continuous fun p : unitInterval × ℂ => iF p.1 (J p.1 (E.symm p.2)) :=
    hI.comp (continuous_fst.prodMk hCJ)
  have hCK : Continuous fun p : unitInterval × ℂ => K p.1 (iF p.1 (J p.1 (E.symm p.2))) :=
    hK.comp (continuous_fst.prodMk hCI)
  have hCN : Continuous fun p : unitInterval × ℂ => N p.1 p.2 := E.continuous.comp hCK
  have hP (z : ℂ) : H (planeVerticalTranslation L z) = planeVerticalTranslation B (H z) := by
    obtain ⟨v,rfl⟩ := E.surjective z
    change H (planeVerticalTranslation L (physicalFermiPlane v)) = _
    rw [← physicalFermiPlane_dilation,hN₁,hN₁,hPeriod,inv_smul_smul]
    exact physicalFermiPlane_dilation _ _
  obtain ⟨R,hR,hSign⟩ := periodic_plane_transverse_sign_unbased H N hCN hN₀ rfl L B hL hB hP
  refine ⟨R,hR,fun z hz => ?_⟩
  have h := hSign (E (P⁻¹ • z)) hz
  rw [hN₁,smul_inv_smul] at h
  exact h

end WP.V5.Local.MarkedReference

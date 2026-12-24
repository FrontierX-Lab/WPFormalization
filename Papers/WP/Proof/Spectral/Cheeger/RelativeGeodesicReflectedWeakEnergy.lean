import Papers.WP.Proof.Geometry.OrientedBoundaryReflectionLift
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy
import Papers.WP.Proof.Geometry.ActualWeakInwardReflection.RadialPhysicalEnergyReflection

/-! The literal weak-gradient transport law for reflection in a genuine
hyperbolic wall, including exact hyperbolic energy-density invariance. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel.ConvexDomain

/-- The actual framed reflection in Euclidean upper-half-plane coordinates. -/
def frameReflectionPlane (P : SL(2, ℝ)) : Plane → Plane :=
  moebiusPlane P ∘ radialReflection ∘ moebiusPlane P⁻¹

theorem radialReflection_actual (z : ℍ) :
    radialReflection (z.re, z.im) = ((UpperHalfPlane.J • z).re, (UpperHalfPlane.J • z).im) := by
  have he : ((UpperHalfPlane.J • z : ℍ) : ℂ) = -star (z : ℂ) := UpperHalfPlane.coe_J_smul z
  apply Prod.ext
  · simpa [radialReflection] using (congrArg Complex.re he).symm
  · simpa [radialReflection] using (congrArg Complex.im he).symm

theorem frameReflectionPlane_actual (P : SL(2, ℝ)) (z : ℍ) :
    frameReflectionPlane P (z.re, z.im) = ((frameReflection P z).re, (frameReflection P z).im) := by
  simp only [frameReflectionPlane, Function.comp_apply, moebiusPlane_actual,
    radialReflection_actual]
  rfl

def reflectedOpenSet (P : SL(2, ℝ)) (Ω : Set Plane) : Set Plane :=
  framedOpenSet P (radialReflection ⁻¹' framedOpenSet P⁻¹ Ω)

theorem isOpen_reflectedOpenSet (P : SL(2, ℝ)) {Ω : Set Plane} (hΩ : IsOpen Ω) :
    IsOpen (reflectedOpenSet P Ω) :=
  isOpen_framedOpenSet _ ((isOpen_framedOpenSet _ hΩ).preimage
    radialReflection_contDiff.continuous)

theorem reflectedOpenSet_subset_upper (P : SL(2, ℝ)) (Ω : Set Plane) :
    reflectedOpenSet P Ω ⊆ upperPlane := inter_subset_left

theorem mem_reflectedOpenSet_coords (P : SL(2, ℝ)) (Ω : Set Plane) (z : ℍ) :
    (z.re, z.im) ∈ reflectedOpenSet P Ω ↔
      ((frameReflection P z).re, (frameReflection P z).im) ∈ Ω := by
  change (0 < z.im ∧ (0 < (radialReflection (moebiusPlane P⁻¹ (z.re, z.im))).2 ∧
    moebiusPlane (P⁻¹)⁻¹ (radialReflection (moebiusPlane P⁻¹ (z.re, z.im))) ∈ Ω)) ↔ _
  rw [inv_inv, moebiusPlane_actual, radialReflection_actual, moebiusPlane_actual]
  exact ⟨fun h => h.2.2, fun h => ⟨z.im_pos, (UpperHalfPlane.J • (P⁻¹ • z) : ℍ).im_pos, h⟩⟩

private theorem verticalReflection_weakGradient
    {Ω : Set Plane} (hΩ : IsOpen Ω) (u gx gy : Plane → ℂ)
    (hw : WeakGradientOn Ω u gx gy) :
    WeakGradientOn (radialReflection ⁻¹' Ω) (u ∘ radialReflection)
      (fun p => -gx (radialReflection p)) (gy ∘ radialReflection) := by
  have hchange := ApprovedClassical.weak_coordinate_change Ω (radialReflection ⁻¹' Ω)
    hΩ (hΩ.preimage radialReflection_contDiff.continuous)
    radialReflection radialReflection radialReflection_contDiff.contDiffOn
    radialReflection_contDiff.contDiffOn
    (fun p hp => show radialReflection (radialReflection p) ∈ Ω by
      rwa [radialReflection_involution])
    (fun _ hp => hp) (fun p _ => radialReflection_involution p)
    (fun p _ => radialReflection_involution p) u gx gy hw
  have hx (p : Plane) : fderiv ℝ radialReflection p (1, 0) = (-1, 0) := by
    rw [radialReflection_fderiv]
  have hy (p : Plane) : fderiv ℝ radialReflection p (0, 1) = (0, 1) := by
    rw [radialReflection_fderiv]
    simp
  simpa only [hx, hy, Pi.neg_apply, Function.comp_def, neg_one_smul, zero_smul,
    one_smul, add_zero, zero_add] using hchange

private def hyperbolicWeakDensity (gx gy : Plane → ℂ) (z : ℍ) : ℝ :=
  z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)

/-- Reflection transports actual weak derivatives on the reflected open
set. The transformed density at every point is the old density at its
genuine reflection, with the full Poincaré metric normalization. -/
theorem actual_frameReflection_weakGradient
    (P : SL(2, ℝ)) {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩup : Ω ⊆ upperPlane)
    (u gx gy : Plane → ℂ) (hw : WeakGradientOn Ω u gx gy) :
    ∃ Gx Gy : Plane → ℂ,
      WeakGradientOn (reflectedOpenSet P Ω) (u ∘ frameReflectionPlane P) Gx Gy ∧
      ∀ z : ℍ,
        z.im ^ 2 * (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2) =
        (frameReflection P z).im ^ 2 *
          (‖gx ((frameReflection P z).re, (frameReflection P z).im)‖ ^ 2 +
           ‖gy ((frameReflection P z).re, (frameReflection P z).im)‖ ^ 2) := by
  let Ax := moebiusWeakGradientX P⁻¹ gx gy
  let Ay := moebiusWeakGradientY P⁻¹ gx gy
  let Bx p := -Ax (radialReflection p)
  let By := Ay ∘ radialReflection
  let W₁ := framedOpenSet P⁻¹ Ω
  let W₂ := radialReflection ⁻¹' W₁
  have hW₁ : IsOpen W₁ := isOpen_framedOpenSet _ hΩ
  have hW₂ : IsOpen W₂ := hW₁.preimage radialReflection_contDiff.continuous
  have hW₂up : W₂ ⊆ upperPlane := by
    intro p hp
    exact (show 0 < (radialReflection p).2 from (show radialReflection p ∈ W₁ from hp).1)
  have h₁ : WeakGradientOn W₁ (u ∘ moebiusPlane P) Ax Ay := by
    simpa only [inv_inv] using actual_moebius_weakGradient_transport P⁻¹ hΩ hΩup u gx gy hw
  have h₂ : WeakGradientOn W₂ ((u ∘ moebiusPlane P) ∘ radialReflection) Bx By :=
    verticalReflection_weakGradient hW₁ _ Ax Ay h₁
  refine ⟨moebiusWeakGradientX P Bx By, moebiusWeakGradientY P Bx By, ?_, ?_⟩
  · exact actual_moebius_weakGradient_transport P hW₂ hW₂up _ _ _ h₂
  · intro z
    change hyperbolicWeakDensity (moebiusWeakGradientX P Bx By)
      (moebiusWeakGradientY P Bx By) z =
      hyperbolicWeakDensity gx gy (frameReflection P z)
    have hA (v : ℍ) :
        hyperbolicWeakDensity Ax Ay v = hyperbolicWeakDensity gx gy (P • v) := by
      simpa only [hyperbolicWeakDensity, inv_smul_smul, Ax, Ay] using
        actual_moebius_weak_density P⁻¹ gx gy (P • v)
    have hB (v : ℍ) :
        hyperbolicWeakDensity Bx By v = hyperbolicWeakDensity Ax Ay (UpperHalfPlane.J • v) := by
      have him : (UpperHalfPlane.J • v : ℍ).im = v.im := by
        exact (congrArg Prod.snd (radialReflection_actual v)).symm
      simp only [hyperbolicWeakDensity, Bx, By, Pi.neg_apply, Function.comp_apply, norm_neg,
        radialReflection_actual, him]
    have hP : hyperbolicWeakDensity (moebiusWeakGradientX P Bx By)
        (moebiusWeakGradientY P Bx By) z = hyperbolicWeakDensity Bx By (P⁻¹ • z) :=
      by simpa only [hyperbolicWeakDensity, smul_inv_smul] using
        actual_moebius_weak_density P Bx By (P⁻¹ • z)
    rw [hP, hB, hA]
    rfl

end WP.V5.Stage1.FermiCollar

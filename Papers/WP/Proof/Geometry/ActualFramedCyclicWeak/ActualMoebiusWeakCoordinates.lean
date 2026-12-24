import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicH1Recovery

/-! Genuine positive Mobius coordinates on the upper half-plane.  The weak
chain rule is used only after proving the actual inverse and local domains. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def moebiusPlane (A : SL(2, ℝ)) (p : Plane) : Plane :=
  Complex.equivRealProdCLM
    (moebiusComplex (Matrix.SpecialLinearGroup.mapGL ℝ A)
      (Complex.equivRealProdCLM.symm p))

theorem moebiusPlane_actual (A : SL(2, ℝ)) (z : ℍ) :
    moebiusPlane A (z.re, z.im) = ((A • z).re, (A • z).im) := by
  change Complex.equivRealProdCLM
    (↑((Matrix.SpecialLinearGroup.mapGL ℝ A) • UpperHalfPlane.ofComplex (z : ℂ)) : ℂ) = _
  rw [UpperHalfPlane.ofComplex_apply]
  rfl

theorem moebiusPlane_maps_upper (A : SL(2, ℝ)) : MapsTo (moebiusPlane A) upperPlane upperPlane := by
  intro p hp
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  have h := moebiusPlane_actual A z
  change 0 < (moebiusPlane A (z.re, z.im)).2
  rw [h]
  exact (A • z).im_pos

theorem contDiffOn_moebiusPlane (A : SL(2, ℝ)) :
    ContDiffOn ℝ 1 (moebiusPlane A) upperPlane := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hg : 0 < g.val.det := by simp [g]
  have hm : ContDiffOn ℝ 1 (moebiusComplex g) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have ha : ContDiffAt ℂ 1 (moebiusComplex g) z :=
      (UpperHalfPlane.analyticAt_smul hg (⟨z, hz⟩ : ℍ)).contDiffAt
    exact (ha.restrict_scalars ℝ).contDiffWithinAt
  exact Complex.equivRealProdCLM.contDiff.comp_contDiffOn
    (hm.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp))

theorem moebiusPlane_inv (A : SL(2, ℝ)) (p : Plane) (hp : p ∈ upperPlane) :
    moebiusPlane A⁻¹ (moebiusPlane A p) = p := by
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  change moebiusPlane A⁻¹ (moebiusPlane A (z.re, z.im)) = _
  rw [moebiusPlane_actual, moebiusPlane_actual, inv_smul_smul]
  rfl

theorem moebiusPlane_inv_right (A : SL(2, ℝ)) (p : Plane) (hp : p ∈ upperPlane) :
    moebiusPlane A (moebiusPlane A⁻¹ p) = p := by
  simpa only [inv_inv] using moebiusPlane_inv A⁻¹ p hp

def framedOpenSet (A : SL(2, ℝ)) (Omega : Set Plane) : Set Plane :=
  upperPlane ∩ moebiusPlane A⁻¹ ⁻¹' Omega

theorem isOpen_framedOpenSet (A : SL(2, ℝ)) {Omega : Set Plane} (hOmega : IsOpen Omega) :
    IsOpen (framedOpenSet A Omega) :=
  (contDiffOn_moebiusPlane A⁻¹).continuousOn.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_snd) hOmega

def moebiusWeakGradientX (A : SL(2, ℝ)) (gx gy : Plane → ℂ) (p : Plane) : ℂ :=
  coordinateCotangent (gx (moebiusPlane A⁻¹ p)) (gy (moebiusPlane A⁻¹ p))
    (fderiv ℝ (moebiusPlane A⁻¹) p (1, 0))

def moebiusWeakGradientY (A : SL(2, ℝ)) (gx gy : Plane → ℂ) (p : Plane) : ℂ :=
  coordinateCotangent (gx (moebiusPlane A⁻¹ p)) (gy (moebiusPlane A⁻¹ p))
    (fderiv ℝ (moebiusPlane A⁻¹) p (0, 1))

theorem actual_moebius_weakGradient_transport (A : SL(2, ℝ))
    {Omega : Set Plane} (hOmega : IsOpen Omega) (hupper : Omega ⊆ upperPlane)
    (u gx gy : Plane → ℂ) (hweak : WeakGradientOn Omega u gx gy) :
    WeakGradientOn (framedOpenSet A Omega) (u ∘ moebiusPlane A⁻¹)
      (moebiusWeakGradientX A gx gy) (moebiusWeakGradientY A gx gy) := by
  apply ApprovedClassical.weak_coordinate_change Omega (framedOpenSet A Omega)
    hOmega (isOpen_framedOpenSet A hOmega) (moebiusPlane A) (moebiusPlane A⁻¹)
    ((contDiffOn_moebiusPlane A).mono hupper)
    ((contDiffOn_moebiusPlane A⁻¹).mono inter_subset_left)
    (fun p hp => ⟨moebiusPlane_maps_upper A (hupper hp), by
      rw [Set.mem_preimage, moebiusPlane_inv A p (hupper hp)]; exact hp⟩)
    (fun _ hp => hp.2)
    (fun p hp => moebiusPlane_inv A p (hupper hp))
    (fun p hp => moebiusPlane_inv_right A p hp.1) u gx gy hweak

end WP.V5.Stage1.FermiCollar

import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The exact open-overlap weak-gradient locality needed to assemble actual
collar modifications. This is a proof from Mathlib smooth partitions, not
an assumed global H1 or energy-comparison field. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology Manifold

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem locallyIntegrableOn_union_open {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    {f : Plane → ℂ} (hfU : LocallyIntegrableOn f U volume)
    (hfV : LocallyIntegrableOn f V volume) : LocallyIntegrableOn f (U ∪ V) volume := by
  intro x hx
  rcases hx with hx | hx
  · have h := hfU x hx
    rw [hU.nhdsWithin_eq hx] at h
    exact h.filter_mono nhdsWithin_le_nhds
  · have h := hfV x hx
    rw [hV.nhdsWithin_eq hx] at h
    exact h.filter_mono nhdsWithin_le_nhds

/-- Compact supported tests may be integrated on the full plane. -/
theorem actual_test_mul_integral_full (Omega : Set Plane) (phi : Plane → ℝ)
    (hs : tsupport phi ⊆ Omega) (f : Plane → ℂ) :
    (∫ p in Omega, f p * (phi p : ℂ)) = ∫ p, f p * (phi p : ℂ) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hz : phi p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hs h))
  simp only [hz, Complex.ofReal_zero, mul_zero]

theorem actual_test_mul_integrable {Omega : Set Plane} (hOmega : IsOpen Omega)
    (phi : Plane → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ Omega)
    (f : Plane → ℂ) (hf : LocallyIntegrableOn f Omega volume) :
    Integrable (fun p => f p * (phi p : ℂ)) volume := by
  let t : TestFunction ⟨Omega, hOmega⟩ ℝ ⊤ := ⟨phi, hphi, hc, hs⟩
  simpa only [t, TestFunction.coe_mk, Complex.real_smul, mul_comm] using t.integrable_smul hf

/-- The two coordinate IBP equations, in unrestricted integral form. -/
theorem weakGradientOn_full_formula {Omega : Set Plane} {f gx gy : Plane → ℂ}
    (h : WeakGradientOn Omega f gx gy) (phi : Plane → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ Omega) :
    (∫ p, f p * (testX phi p : ℂ)) = -(∫ p, gx p * (phi p : ℂ)) ∧
    (∫ p, f p * (testY phi p : ℂ)) = -(∫ p, gy p * (phi p : ℂ)) := by
  have hd (v : Plane) : tsupport (fun p => fderiv ℝ phi p v) ⊆ Omega :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have ht := h.2.2.2 phi hphi hc hs
  rw [actual_test_mul_integral_full Omega phi hs gx,
    actual_test_mul_integral_full Omega phi hs gy] at ht
  rw [actual_test_mul_integral_full Omega (testX phi) (hd (1, 0)) f,
    actual_test_mul_integral_full Omega (testY phi) (hd (0, 1)) f] at ht
  exact ht

/-- Two genuine compact test functions subordinate to an open cover. -/
theorem actual_two_open_test_decomposition {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    (phi : Plane → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ U ∪ V) :
    ∃ phiU phiV : Plane → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) phiU ∧ ContDiff ℝ (⊤ : ℕ∞) phiV ∧
      HasCompactSupport phiU ∧ HasCompactSupport phiV ∧
      tsupport phiU ⊆ U ∧ tsupport phiV ⊆ V ∧ phi = phiU + phiV := by
  let W : Bool → Set Plane := fun b => if b then V else U
  have hW : ∀ b, IsOpen (W b) := by
    intro b
    cases b
    · exact hU
    · exact hV
  have hcover : tsupport phi ⊆ ⋃ b, W b := by
    intro x hx
    rcases hs hx with hx | hx
    · exact mem_iUnion_of_mem false hx
    · exact mem_iUnion_of_mem true hx
  obtain ⟨rho, hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, Plane)) (isClosed_tsupport phi) W hW hcover
  let phiU : Plane → ℝ := fun x => rho false x * phi x
  let phiV : Plane → ℝ := fun x => rho true x * phi x
  have hdiffU : ContDiff ℝ (⊤ : ℕ∞) phiU := (rho false).contMDiff.contDiff.mul hphi
  have hdiffV : ContDiff ℝ (⊤ : ℕ∞) phiV := (rho true).contMDiff.contDiff.mul hphi
  refine ⟨phiU, phiV, hdiffU, hdiffV, hc.mul_left, hc.mul_left, ?_, ?_, ?_⟩
  · exact (tsupport_mul_subset_left (f := fun x => rho false x) (g := phi)).trans (hrho false)
  · exact (tsupport_mul_subset_left (f := fun x => rho true x) (g := phi)).trans (hrho true)
  · funext x
    by_cases hx : x ∈ tsupport phi
    · have hsum := rho.sum_eq_one hx
      simp only [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hsum
      change phi x = rho false x * phi x + rho true x * phi x
      calc
        phi x = (rho true x + rho false x) * phi x := by rw [hsum, one_mul]
        _ = _ := by ring
    · have hz : phi x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [Pi.add_apply, phiU, phiV, hz, mul_zero, add_zero]

private theorem original_global_weak_test_add {U V : Set Plane} (hU : IsOpen U)
    (hV : IsOpen V) (f g : Plane → ℂ) (phi phiU phiV : Plane → ℝ)
    (hdU : ContDiff ℝ (⊤ : ℕ∞) phiU) (hdV : ContDiff ℝ (⊤ : ℕ∞) phiV)
    (hcU : HasCompactSupport phiU) (hcV : HasCompactSupport phiV)
    (hsU : tsupport phiU ⊆ U) (hsV : tsupport phiV ⊆ V)
    (heq : phi = phiU + phiV) (dir : Plane)
    (hfU : LocallyIntegrableOn f U volume) (hfV : LocallyIntegrableOn f V volume)
    (hgU : LocallyIntegrableOn g U volume) (hgV : LocallyIntegrableOn g V volume)
    (hIU : (∫ p, f p * (fderiv ℝ phiU p dir : ℂ)) = -(∫ p, g p * (phiU p : ℂ)))
    (hIV : (∫ p, f p * (fderiv ℝ phiV p dir : ℂ)) = -(∫ p, g p * (phiV p : ℂ))) :
    (∫ p, f p * (fderiv ℝ phi p dir : ℂ)) = -(∫ p, g p * (phi p : ℂ)) := by
  have hdphiU : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ phiU p dir) :=
    (hdU.fderiv_right (by simp)).clm_apply contDiff_const
  have hdphiV : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ phiV p dir) :=
    (hdV.fderiv_right (by simp)).clm_apply contDiff_const
  have hiDU := actual_test_mul_integrable hU _ hdphiU (hcU.fderiv_apply ℝ dir)
    ((tsupport_fderiv_apply_subset ℝ dir).trans hsU) f hfU
  have hiDV := actual_test_mul_integrable hV _ hdphiV (hcV.fderiv_apply ℝ dir)
    ((tsupport_fderiv_apply_subset ℝ dir).trans hsV) f hfV
  have hiU := actual_test_mul_integrable hU phiU hdU hcU hsU g hgU
  have hiV := actual_test_mul_integrable hV phiV hdV hcV hsV g hgV
  have hd (p : Plane) : fderiv ℝ phi p dir =
      fderiv ℝ phiU p dir + fderiv ℝ phiV p dir := by
    rw [heq, fderiv_add (hdU.differentiable (by simp) p) (hdV.differentiable (by simp) p)]
    rfl
  calc
    (∫ p, f p * (fderiv ℝ phi p dir : ℂ)) =
        ∫ p, f p * (fderiv ℝ phiU p dir : ℂ) +
          f p * (fderiv ℝ phiV p dir : ℂ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        dsimp only
        rw [hd, Complex.ofReal_add, mul_add]
    _ = (∫ p, f p * (fderiv ℝ phiU p dir : ℂ)) +
          (∫ p, f p * (fderiv ℝ phiV p dir : ℂ)) := integral_add hiDU hiDV
    _ = -((∫ p, g p * (phiU p : ℂ)) + (∫ p, g p * (phiV p : ℂ))) := by
      rw [hIU, hIV]
      ring
    _ = -(∫ p, g p * (phi p : ℂ)) := by
      rw [← integral_add hiU hiV]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        simp only [heq, Pi.add_apply, Complex.ofReal_add, mul_add]

/-- Genuine open-overlap assembly for the original distributional gradient.
No trace, energy or PDE assertion is used as a premise. -/
theorem weakGradientOn_union_open {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    {f gx gy : Plane → ℂ} (hweakU : WeakGradientOn U f gx gy)
    (hweakV : WeakGradientOn V f gx gy) : WeakGradientOn (U ∪ V) f gx gy := by
  refine ⟨locallyIntegrableOn_union_open hU hV hweakU.1 hweakV.1,
    locallyIntegrableOn_union_open hU hV hweakU.2.1 hweakV.2.1,
    locallyIntegrableOn_union_open hU hV hweakU.2.2.1 hweakV.2.2.1, ?_⟩
  intro phi hphi hc hs
  obtain ⟨phiU, phiV, hdU, hdV, hcU, hcV, hsU, hsV, heq⟩ :=
    actual_two_open_test_decomposition hU hV phi hphi hc hs
  have hu := weakGradientOn_full_formula hweakU phiU hdU hcU hsU
  have hv := weakGradientOn_full_formula hweakV phiV hdV hcV hsV
  have hX := original_global_weak_test_add hU hV f gx phi phiU phiV hdU hdV
    hcU hcV hsU hsV heq (1, 0) hweakU.1 hweakV.1 hweakU.2.1 hweakV.2.1 hu.1 hv.1
  have hY := original_global_weak_test_add hU hV f gy phi phiU phiV hdU hdV
    hcU hcV hsU hsV heq (0, 1) hweakU.1 hweakV.1 hweakU.2.2.1 hweakV.2.2.1 hu.2 hv.2
  have hd (v : Plane) : tsupport (fun p => fderiv ℝ phi p v) ⊆ U ∪ V :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  rw [actual_test_mul_integral_full (U ∪ V) (testX phi) (hd (1, 0)) f,
    actual_test_mul_integral_full (U ∪ V) (testY phi) (hd (0, 1)) f,
    actual_test_mul_integral_full (U ∪ V) phi hs gx,
    actual_test_mul_integral_full (U ∪ V) phi hs gy]
  exact ⟨hX, hY⟩

/-- Restriction preserves the original weak gradient on every smaller test domain. -/
theorem weakGradientOn_mono {U Omega : Set Plane} (hsub : U ⊆ Omega)
    {f gx gy : Plane → ℂ} (h : WeakGradientOn Omega f gx gy) :
    WeakGradientOn U f gx gy := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, h.2.2.1.mono_set hsub, ?_⟩
  intro phi hphi hc hs
  have ht := weakGradientOn_full_formula h phi hphi hc (hs.trans hsub)
  have hd (v : Plane) : tsupport (fun p => fderiv ℝ phi p v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  rw [actual_test_mul_integral_full U (testX phi) (hd (1, 0)) f,
    actual_test_mul_integral_full U (testY phi) (hd (0, 1)) f,
    actual_test_mul_integral_full U phi hs gx, actual_test_mul_integral_full U phi hs gy]
  exact ht

/-- Only a.e. representatives of the same actual weak derivatives are changed. -/
theorem weakGradientOn_congr_gradient_ae {Omega : Set Plane}
    {f gx gy Gx Gy : Plane → ℂ} (h : WeakGradientOn Omega f gx gy)
    (hx : gx =ᵐ[volume.restrict Omega] Gx) (hy : gy =ᵐ[volume.restrict Omega] Gy) :
    WeakGradientOn Omega f Gx Gy := by
  refine ⟨h.1, LocallyIntegrableOn.congr hx h.2.1,
    LocallyIntegrableOn.congr hy h.2.2.1, ?_⟩
  intro phi hphi hc hs
  obtain ⟨hX, hY⟩ := h.2.2.2 phi hphi hc hs
  constructor
  · rw [hX]
    congr 1
    exact integral_congr_ae (hx.mono fun p hp =>
      congrArg (fun c : ℂ => c * (phi p : ℂ)) hp)
  · rw [hY]
    congr 1
    exact integral_congr_ae (hy.mono fun p hp =>
      congrArg (fun c : ℂ => c * (phi p : ℂ)) hp)

end WP.V5.Stage1.FermiCollar

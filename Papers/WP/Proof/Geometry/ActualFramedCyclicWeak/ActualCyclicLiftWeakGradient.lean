import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy

/-! The actual cyclic quotient lift, rather than a replacement function,
receives the transported weak derivatives in its original upper-plane chart. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification
open WP.V5.Task2.CriticalMoving

theorem weakGradientOn_congr_function {Omega : Set Plane} (hOmega : MeasurableSet Omega)
    {f u gx gy : Plane → ℂ} (hfu : EqOn f u Omega)
    (h : WeakGradientOn Omega f gx gy) : WeakGradientOn Omega u gx gy := by
  have hae : f =ᵐ[volume.restrict Omega] u := ae_restrict_of_forall_mem hOmega hfu
  refine ⟨LocallyIntegrableOn.congr hae h.1, h.2.1, h.2.2.1, ?_⟩
  intro phi hphi hcompact hsupp
  obtain ⟨hx, hy⟩ := h.2.2.2 phi hphi hcompact hsupp
  constructor
  · rw [← hx]
    exact integral_congr_ae (hae.symm.mono fun p hp =>
      congrArg (fun c : ℂ => c * (testX phi p : ℂ)) hp)
  · rw [← hy]
    exact integral_congr_ae (hae.symm.mono fun p hp =>
      congrArg (fun c : ℂ => c * (testY phi p : ℂ)) hp)

theorem axialFermiChart_plane (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    axialFermiChart A hA z = physicalFermiInverse (translationLength A)
      (moebiusPlane (conjugator A hA)⁻¹ (z.re, z.im)) := by
  rw [moebiusPlane_actual]
  rfl

theorem actual_periodic_cyclic_lift_eq (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (w : Plane → ℂ) (hp : cylinderPeriodic w) :
    EqOn (planeLift (Subgroup.zpowers A) (periodicCyclicFunction A hA w hp))
      ((w ∘ physicalFermiInverse (translationLength A)) ∘ moebiusPlane (conjugator A hA)⁻¹)
      upperPlane := by
  intro p hpu
  let z : ℍ := ⟨⟨p.1, p.2⟩, hpu⟩
  have he := actual_complex_lift_projection (Subgroup.zpowers A)
    (periodicCyclicFunction A hA w hp) z
  change planeLift (Subgroup.zpowers A) (periodicCyclicFunction A hA w hp) p = _ at he
  rw [he, periodicCyclicFunction_projection, axialFermiChart_plane]
  rfl

theorem actual_cyclic_lift_weakGradient (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (lo hi : ℝ) (w gx gy : Plane → ℂ) (hp : cylinderPeriodic w)
    (hw : WeakGradientOn (openCylinder lo hi) w gx gy) :
    WeakGradientOn
      (framedOpenSet (conjugator A hA) (physicalFermiStrip (translationLength A) lo hi))
      (planeLift (Subgroup.zpowers A) (periodicCyclicFunction A hA w hp))
      (moebiusWeakGradientX (conjugator A hA)
        (fermiWeakGradientX (translationLength A) gx gy)
        (fermiWeakGradientY (translationLength A) gx gy))
      (moebiusWeakGradientY (conjugator A hA)
        (fermiWeakGradientX (translationLength A) gx gy)
        (fermiWeakGradientY (translationLength A) gx gy)) := by
  have hfermi := actual_fermi_weakGradient_transport (translationLength A) lo hi
    (translationLength_pos A hA).ne' w gx gy hw
  have hframe := actual_moebius_weakGradient_transport (conjugator A hA)
    (isOpen_physicalFermiStrip (translationLength A) lo hi) inter_subset_left
    (w ∘ physicalFermiInverse (translationLength A))
    (fermiWeakGradientX (translationLength A) gx gy)
    (fermiWeakGradientY (translationLength A) gx gy) hfermi
  apply weakGradientOn_congr_function
    (isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ lo hi)).measurableSet
    (fun p hp' => (actual_periodic_cyclic_lift_eq A hA w hp hp'.1).symm) hframe

theorem actual_cyclic_weak_energy_eq (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (lo hi : ℝ) (gx gy : Plane → ℂ) :
    actualWeakPieceEnergy
      ((fun z : ℍ => conjugator A hA • z) '' actualFermiCell (translationLength A) lo hi)
      (moebiusWeakGradientX (conjugator A hA)
        (fermiWeakGradientX (translationLength A) gx gy)
        (fermiWeakGradientY (translationLength A) gx gy))
      (moebiusWeakGradientY (conjugator A hA)
        (fermiWeakGradientX (translationLength A) gx gy)
        (fermiWeakGradientY (translationLength A) gx gy)) =
      ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (translationLength A) gx gy p)
        ∂modeCellMeasure lo hi := by
  rw [actual_framed_weak_piece_energy]
  exact actual_weakFermiEnergy_eq_physical (translationLength A) lo hi
    (translationLength_pos A hA) gx gy

end WP.V5.Stage1.FermiCollar

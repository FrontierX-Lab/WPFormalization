import Papers.WP.Proof.Geometry.ActualFermiWeakTransport.ActualHyperbolicWeakEnergy

/-! The genuine H2 extension of an original C1 cyclic function: actual weak
coordinate derivatives, original hyperbolic area, full cell L2 mass, and the
same physical factor-three bound. Quotient/global-cut assembly is not assumed. -/

noncomputable section

open MeasureTheory Set Filter
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

/-- The actual upstairs H2 function and its whole periodic trace supply the
extension. The conclusion contains actual weak derivatives and actual H2
volume integrals, rather than a model energy or a prescribed coefficient field. -/
theorem actual_H2_H1_glued_extension (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f : Plane → ℂ) (hf : ContDiffOn ℝ 1 f upperPlane)
    (hperiod : ∀ r theta : ℝ,
      f (fermiPlane ell (r, theta + 1)) = f (fermiPlane ell (r, theta))) :
    ∃ u gx gy : Plane → ℂ,
      WeakGradientOn (physicalFermiStrip ell 0 (R + 1)) u gx gy ∧
      (∀ r theta : ℝ,
        u (fermiPlane ell (r, theta + 1)) = u (fermiPlane ell (r, theta))) ∧
      (∀ p ∈ upperPlane, R < (physicalFermiInverse ell p).1 → u p = f p) ∧
      actualFermiL2Mass ell 0 (R + 1) u < ⊤ ∧
      actualWeakFermiEnergy ell 0 (R + 1) gx gy ≤
        ENNReal.ofReal (3 * actualModeJacobianEnergy ell R (R + 1) f) := by
  let v : Plane → ℂ := fun p => f (fermiPlane ell p)
  have hvOn : ContDiffOn ℝ 1 v univ :=
    hf.comp (original_contDiff_fermiPlane ell).contDiffOn
      (fun p _ => (fermiPoint p.1 (ell * p.2)).im_pos)
  have hv : ContDiff ℝ 1 v := contDiffOn_univ.mp hvOn
  obtain ⟨w, gxr, gyt, hw, hp, hmass, hsame, hI, hE⟩ :=
    original_outer_H1_glued_extension ell R hell hR hsmall v hv hperiod
  let u := w ∘ physicalFermiInverse ell
  let gx := fermiWeakGradientX ell gxr gyt
  let gy := fermiWeakGradientY ell gxr gyt
  refine ⟨u, gx, gy, actual_fermi_weakGradient_transport ell 0 (R + 1) hell.ne' w gxr gyt hw,
    ?_, ?_, ?_, ?_⟩
  · intro r theta
    dsimp only [u, Function.comp_apply]
    rw [physicalFermiInverse_fermiPlane ell hell.ne',
      physicalFermiInverse_fermiPlane ell hell.ne']
    exact hp r theta
  · intro p hpu hpr
    dsimp only [u, Function.comp_apply]
    rw [hsame (physicalFermiInverse ell p) hpr]
    change f (fermiPlane ell (physicalFermiInverse ell p)) = _
    rw [fermiPlane_physicalFermiInverse ell hell.ne' p hpu]
  · exact actual_fermiL2Mass_finite ell (R + 1) hell (by linarith) w hmass
  · rw [actual_weakFermiEnergy_eq_physical ell 0 (R + 1) hell]
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg ell hell gxr gyt))]
    rw [actualModeJacobianEnergy_eq_physical ell R (R + 1) hell.ne' f hf]
    exact ENNReal.ofReal_le_ofReal hE

end WP.V5.Stage1.FermiCollar

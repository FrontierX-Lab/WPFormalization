import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualNativeTrimmedOuterUnit
import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualChildDomainH1Trace

/-! EVERY actual original caller-boundary now supplies both true H1 traces
of an arbitrary function on the SAME genuinely trimmed quotient piece.
No C1 representative, periodic raw gradient, chart energy, choice of inward
side or trace value is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_trimmed_native_boundary_H1_traces (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_native_boundary_trimmed_interior_nonempty Gamma F hs hd z hz k b hb hsmall) u)
          gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
    let R := physicalTrimmingRadius ell b
    let w := (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
      (actual_native_boundary_trimmed_interior_nonempty Gamma F hs hd z hz k b hb hsmall) u ∘
        moebiusPlane A) ∘ fermiPlane ell
    let Gx := framedFermiWeakGradientX A ell gx gy
    let Gy := framedFermiWeakGradientY A ell gx gy
    ∃ lo hi : ℝ, ((lo = R ∧ hi = R + 1) ∨ (lo = -(R + 1) ∧ hi = -R)) ∧
      ∃ qL qR : ℝ → ℂ,
        hasCylinderH1Traces lo hi w (cylinderWeakPeriodization Gx)
          (cylinderWeakPeriodization Gy) qL qR ∧
        cylinderWeakPeriodization Gx =ᵐ[volume.restrict (openCylinder lo hi)] Gx ∧
        cylinderWeakPeriodization Gy =ᵐ[volume.restrict (openCylinder lo hi)] Gy ∧
        (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell Gx Gy p)
          ∂modeCellMeasure lo hi) ≤ domainGradientEnergy (pieceGroup Gamma F z)
            (actualTrimmedPieceDomain Gamma F z b) gx gy := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
  let R := physicalTrimmingRadius ell b
  have hell : 0 < ell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
  have hb' : ell < b := hb i.val.1.val i.val.1.property
  have hR : 0 < R := physicalTrimmingRadius_pos ell b hell hb'
  have hwide : R + 1 < Real.arsinh (1 / Real.sinh (ell / 2)) :=
    physical_trimming_outer_unit_lt_standard ell b hell hb' hsmall
  obtain hpos | hneg := actual_native_boundary_trimmed_outer_unit
    Gamma F hs hd z hz k b hb hsmall
  · refine ⟨R, R + 1, Or.inl ⟨rfl, rfl⟩, ?_⟩
    apply actual_child_domain_H1_traces Gamma F hs hd z hz i.val.1.val i.val.1.property
      i.val.2 i.property (actualTrimmedPieceDomain Gamma F z b)
      (actualTrimmedPieceDomain_invariant Gamma F z b)
      (actualTrimmedPieceDomain_closed Gamma F z b)
      (actual_native_boundary_trimmed_interior_nonempty Gamma F hs hd z hz k b hb hsmall)
      R (R + 1) (by linarith) hpos ?_ u hu gx gy hw hE
    intro r hr
    rw [abs_of_pos (by linarith [hr.1])]
    exact hr.2.trans_lt hwide
  · refine ⟨-(R + 1), -R, Or.inr ⟨rfl, rfl⟩, ?_⟩
    apply actual_child_domain_H1_traces Gamma F hs hd z hz i.val.1.val i.val.1.property
      i.val.2 i.property (actualTrimmedPieceDomain Gamma F z b)
      (actualTrimmedPieceDomain_invariant Gamma F z b)
      (actualTrimmedPieceDomain_closed Gamma F z b)
      (actual_native_boundary_trimmed_interior_nonempty Gamma F hs hd z hz k b hb hsmall)
      (-(R + 1)) (-R) (by linarith) hneg ?_ u hu gx gy hw hE
    intro r hr
    rw [abs_of_neg (by linarith [hr.2])]
    exact (by linarith [hr.1] : -r ≤ R + 1).trans_lt hwide

end WP.V5.Stage1.FermiCollar

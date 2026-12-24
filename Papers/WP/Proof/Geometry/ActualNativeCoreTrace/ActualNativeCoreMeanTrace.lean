import Papers.WP.Proof.Geometry.ActualCylinderTraceIdentification.ActualNativeAmbientEndpointSum

/-! The original geodesic caller's NORMAL variance-gap hypothesis is consumed
with the genuine trimmed extension and actual ambient endpoint identification.
No gap inhabitant, trimmed Neumann operator or star comparison is supplied. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Task2.CriticalMoving

theorem actual_native_core_mean_trace_bound (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
    (gamma : ℝ) (hgamma : 0 < gamma)
    (hgap : originalNeumannVarianceGap (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      (pieceDomain_interior_nonempty Gamma F z hz) gamma)
    (u : OrbitSurface Gamma → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Gamma u)
    (hE : WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG (hu.2.toLp u) < ⊤) :
    let K := pieceGroup Gamma F z
    let C := actualTrimmedPieceDomain Gamma F z b
    let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let U := u ∘ closedPieceAmbientMap Gamma F z ∘ actualTrimmedPieceInclusion Gamma F z b
    let gx := fun p => fderiv ℝ (planeLift Gamma u) p (1, 0)
    let gy := fun p => fderiv ℝ (planeLift Gamma u) p (0, 1)
    let v := fun k : B => fun p : Plane =>
      u (OrbitSurface.projection Gamma
        ((actualPrimitiveFermiChart Gamma (lift k).val.1.val).symm p))
    ∃ lo hi r : B → ℝ,
      (∀ k : B, (((lo k = R k ∧ hi k = R k + 1 ∧ r k = R k) ∨
          (lo k = -(R k + 1) ∧ hi k = -R k ∧ r k = -R k)) ∧
        ((actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2).symm ''
          (Ioo (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆ interior C))) ∧
      ENNReal.ofReal b *
        (∑' k : B, ENNReal.ofReal (‖(∫ theta, v k (r k, theta) ∂circleMeasure) -
          (⨍ y, U y ∂canonicalArea K C)‖ ^ 2)) ≤
        ENNReal.ofReal (2 * (4 / gamma + 1)) * domainGradientEnergy K C gx gy := by
  dsimp only
  let K := pieceGroup Gamma F z
  let C := actualTrimmedPieceDomain Gamma F z b
  let U := u ∘ closedPieceAmbientMap Gamma F z ∘ actualTrimmedPieceInclusion Gamma F z b
  let gx := fun p => fderiv ℝ (planeLift Gamma u) p (1, 0)
  let gy := fun p => fderiv ℝ (planeLift Gamma u) p (0, 1)
  let E := domainGradientEnergy K C gx gy
  let m := ⨍ y, U y ∂canonicalArea K C
  obtain ⟨lo, hi, r, hspec, hbound⟩ := actual_native_ambient_centered_endpoint_sum
    Gamma F hs hd z hz b hb hsmall hG u hu hE
  refine ⟨lo, hi, r, hspec, ?_⟩
  have hrest := actual_ambient_trimmed_L2_weak_restriction Gamma F hs hd z hz b hb hsmall u hu
  have henergy : E < ⊤ := lt_of_le_of_lt
    (actual_ambient_trimmed_gradient_energy_le_closed Gamma F z hz b hG u hu) hE
  have hvar := actual_trimmed_poincare_from_original_gap Gamma hf F hs hd z hz b hb hsmall
    gamma hgamma hgap U hrest.1 gx gy hrest.2 henergy
  have hbound' := (hbound m).trans (mul_le_mul_of_nonneg_left
    (add_le_add hvar le_rfl) bot_le)
  have hconst : 0 ≤ 4 / gamma := div_nonneg (by norm_num) hgamma.le
  calc
    _ ≤ 2 * (ENNReal.ofReal (4 / gamma) * E + E) := hbound'
    _ = ENNReal.ofReal (2 * (4 / gamma + 1)) * E := by
      rw [ENNReal.ofReal_mul (p := 2) (by norm_num),
        ENNReal.ofReal_add hconst (by norm_num)]
      norm_num only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
      ring

end WP.V5.Stage1.FermiCollar

import Papers.WP.Proof.Geometry.ActualCylinderTraceIdentification.ActualAmbientTraceIdentification

/-! The actual ambient smooth function supplies the entire native boundary
mean estimate. H1 traces are identified from their original approximation,
and the actual deck translate is removed by the quotient action itself. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Task2.CriticalMoving

theorem actual_native_ambient_centered_endpoint_sum (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma))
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
      ∀ c : ℂ, ENNReal.ofReal b *
        (∑' k : B, ENNReal.ofReal (‖(∫ theta, v k (r k, theta) ∂circleMeasure) - c‖ ^ 2)) ≤
        2 * (quotientCenteredSquareMass K C U c + domainGradientEnergy K C gx gy) := by
  dsimp only
  let K := pieceGroup Gamma F z
  let C := actualTrimmedPieceDomain Gamma F z b
  let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let R := fun k : B => physicalTrimmingRadius (ell k) b
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  let U := u ∘ closedPieceAmbientMap Gamma F z ∘ actualTrimmedPieceInclusion Gamma F z b
  let gx := fun p => fderiv ℝ (planeLift Gamma u) p (1, 0)
  let gy := fun p => fderiv ℝ (planeLift Gamma u) p (0, 1)
  let v := fun k : B => fun p : Plane => u (OrbitSurface.projection Gamma
    ((actualPrimitiveFermiChart Gamma (lift k).val.1.val).symm p))
  have hrest := actual_ambient_trimmed_L2_weak_restriction Gamma F hs hd z hz b hb hsmall u hu
  have henergy : domainGradientEnergy K C gx gy < ⊤ :=
    lt_of_le_of_lt (actual_ambient_trimmed_gradient_energy_le_closed Gamma F z hz b hG u hu) hE
  obtain ⟨lo, hi, qL, qR, q, hspec, hbound⟩ := actual_native_centered_endpoint_sum
    Gamma F hs hd z hz b hb hsmall U hrest.1 gx gy hrest.2 henergy
  have hside (k : B) : (lo k = R k ∧ hi k = R k + 1 ∧ q k = qL k) ∨
      (lo k = -(R k + 1) ∧ hi k = -R k ∧ q k = qR k) := (hspec k).1
  let r := fun k : B => if lo k = R k then R k else -R k
  have hR (k : B) : 0 < R k := physicalTrimmingRadius_pos (ell k) b
    (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k)
    (hb (lift k).val.1.val (lift k).val.1.property)
  have hlen (k : B) : hi k = lo k + 1 := by
    rcases hside k with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _⟩ <;> linarith
  have htrace (k : B) := (hspec k).2.2
  have hinside (k : B) (p : Plane) (hp : p ∈ openCylinder (lo k) (lo k + 1)) :
      A k • fermiPoint p.1 (ell k * p.2) ∈ interior C := by
    change actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2 •
      fermiPoint p.1 (Classes.length Gamma (lift k).val.1.val * p.2) ∈ interior C
    rw [← actualCutLiftFermiChart_symm_frame Gamma (lift k).val.1.val (lift k).val.2 p]
    apply (hspec k).2.1
    refine ⟨p, ⟨?_, mem_univ _⟩, rfl⟩
    rw [hlen k]
    exact hp
  have hq (k : B) : q k =ᵐ[circleMeasure] fun theta => v k (r k, theta) := by
    have ht := htrace k
    rw [hlen k] at ht
    have ht' := actual_ambient_trimmed_Fermi_traces Gamma F hs hd z hz b hb hsmall u
      (hu.1.of_le (by simp)) (A k) (ell k) (lo k) _ _ (qL k) (qR k) (hinside k) ht
    have hframe := actual_deck_frame_pullback_eq Gamma u (lift k).val.1.val (lift k).val.2
    rcases hside k with ⟨hlo, _hhi, hqk⟩ | ⟨hlo, hhi, hqk⟩
    · rw [hqk]
      filter_upwards [ht'.1] with theta htheta
      rw [htheta, hlo]
      simpa only [r, ite_eq_left hlo, A, ell, v, finiteCutBoundaryPeriod] using
        congrFun hframe (R k, theta)
    · have hn : lo k ≠ R k := by rw [hlo]; linarith [hR k]
      rw [hqk]
      filter_upwards [ht'.2] with theta htheta
      rw [htheta, ← hlen k, hhi]
      simpa only [r, ite_eq_right hn, A, ell, v, finiteCutBoundaryPeriod] using
        congrFun hframe (-R k, theta)
  refine ⟨lo, hi, r, ?_, ?_⟩
  · intro k
    refine ⟨?_, (hspec k).2.1⟩
    rcases hside k with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _⟩
    · exact Or.inl ⟨hlo, hhi, by
        change r k = R k
        simp only [r, ite_eq_left hlo]⟩
    · have hn : lo k ≠ R k := by rw [hlo]; linarith [hR k]
      exact Or.inr ⟨hlo, hhi, by
        change r k = -R k
        simp only [r, ite_eq_right hn]⟩
  · intro c
    have hm (k : B) : (∫ theta, q k theta ∂circleMeasure) =
        ∫ theta, v k (r k, theta) ∂circleMeasure := integral_congr_ae (hq k)
    simpa only [hm] using hbound c

end WP.V5.Stage1.FermiCollar

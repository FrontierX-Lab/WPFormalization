import Papers.WP.Proof.Local.TwoRootUnfold.ActualModel
import Papers.WP.Proof.Local.FiberLocalization.Radius

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
namespace WP.V5.Stage1.TwoRootUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FiberLocalization

/-- Actual two-root frame integral over the SAME quotient core collar.
The clipping is literal, not a desired support field, and normalized angle
mass1 turns each root marginal into the physical collar area exactly. -/
theorem two_root_core_collar_integral_bound
    (Gamma : SurfaceGroup) (C : Set UpperHalfPlane)
    (hInv : ∀ g : Deck Gamma, (g : PSL2) • C=C) (r : ℝ)
    (F : FrameBundle Gamma × FrameBundle Gamma → ℝ≥0∞)
    (B : ℝ≥0∞) (hF : ∀ x y, F (x,y) ≤ B) :
    let E := frameBase Gamma ⁻¹' coreNeighborhood Gamma C hInv r
    (∫⁻ x, ∫⁻ y, (E ×ˢ E).indicator F (x,y) ∂frameMeasure Gamma ∂frameMeasure Gamma) ≤
      B*(area Gamma (coreNeighborhood Gamma C hInv r))^2 := by
  let E := frameBase Gamma ⁻¹' coreNeighborhood Gamma C hInv r
  have hE : MeasurableSet E := (measurable_frameBase Gamma)
    (measurableSet_coreNeighborhood Gamma C hInv r)
  have hpoint (x y : FrameBundle Gamma) : (E ×ˢ E).indicator (fun _ => B) (x,y)=
      E.indicator (fun _ => E.indicator (fun _ => B) y) x := by
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [hx,hy,mem_prod]
  have hInner (x : FrameBundle Gamma) :
      (∫⁻ y, (E ×ˢ E).indicator (fun _ => B) (x,y) ∂frameMeasure Gamma)=
        E.indicator (fun _ => B*frameMeasure Gamma E) x := by
    simp_rw [hpoint]
    by_cases hx : x ∈ E
    · simp only [indicator_of_mem hx]
      exact lintegral_indicator_const hE B
    · simp only [indicator_of_notMem hx,lintegral_zero]
  change (∫⁻ x, ∫⁻ y, (E ×ˢ E).indicator F (x,y) ∂frameMeasure Gamma ∂frameMeasure Gamma) ≤ _
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, (E ×ˢ E).indicator (fun _ => B) (x,y) ∂frameMeasure Gamma ∂frameMeasure Gamma := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      by_cases hp : (x,y) ∈ E ×ˢ E
      · simpa only [indicator_of_mem hp] using hF x y
      · simp only [indicator_of_notMem hp,le_refl]
    _ = (B*frameMeasure Gamma E)*frameMeasure Gamma E := by
      simp_rw [hInner]
      exact lintegral_indicator_const hE _
    _ = _ := by
      dsimp only [E]
      rw [frame_neighborhood_measure Gamma C hInv r,pow_two,mul_assoc]

open WP.V5.Stage1 WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry

/-- The bounded two-root integral on the SAME actual graph core, with the
TRUE physical area and WHOLE formal perimeter, and all radii/tests after
the internally constructed exact subgroup/normalization witness. -/
theorem actual_core_two_root_collar_integral_bound
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (K : Finset B.curves.Primitive)
    (q : ℍ) (hq : B.surface.project q ∈ carrier B K)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B K) (hNon : 2 ≤ K.card ∨ ∃ gamma ∈ K, ¬SimpleTrace B gamma)
    (Gamma : SurfaceGroup) (hGamma : Gamma.val.group=CarrierHull.carrierPSLGroup B hc l K q hq) :
    let Q := CoreAmbientCut.actualCorePiece B hc l K q hq N hN hNon
    ∃ hDeck : sourceDeck Q.model.surface=Gamma.val.group,
      ∀ r : ℝ, 0 ≤ r → ∀ (F : FrameBundle Gamma × FrameBundle Gamma → ℝ≥0∞) (C : ℝ≥0∞),
        (∀ x y, F (x,y) ≤ C) →
        let E := frameBase Gamma ⁻¹' coreNeighborhood Gamma Q.model.surface.domain
          (source_core_invariant Q.model.surface Gamma hDeck) r
        (∫⁻ x, ∫⁻ y, (E ×ˢ E).indicator F (x,y) ∂frameMeasure Gamma ∂frameMeasure Gamma) ≤
          C*(Q.model.surface.area univ+ENNReal.ofReal (boundaryLength Q.boundary*Real.sinh r))^2 := by
  obtain ⟨hDeck,k,beta,_hPeriod,hTube⟩ :=
    actual_core_tube_area_with_whole_perimeter B hc l K q hq N hN hNon Gamma hGamma
  refine ⟨hDeck,?_⟩
  intro r hr F C hF
  exact (two_root_core_collar_integral_bound Gamma _
    (source_core_invariant _ Gamma hDeck) r F C hF).trans_eq (by rw [hTube r hr])

end WP.V5.Stage1.TwoRootUnfold

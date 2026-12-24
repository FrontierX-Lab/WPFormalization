import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.PaperComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.ActualRetainedJNorm WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.SupercriticalStar
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance paperWholeComparisonDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance paperWholeComparisonFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- Lemma M.2 on the original cut. The same trimmed area and collar
conductance define the retained star and satisfy the uniform geometric
estimates. The conductance estimate gives its asymptotic for δ/b ≤ 1/4. -/
theorem actual_original_retained_star_comparison
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (K : ℝ) (hK : 0 ≤ K)
    (hdepth : ∀ v (w : (PlanarCut.graph (T.cut o)).Walk root v), w.IsPath → (w.length : ℝ) ≤ K)
    (areaConstant : ℝ) (hAreaConstant : 0 ≤ areaConstant)
    (ha : ∀ i, ((T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) →
      (∑ v ∈ side i, (R v).model.surface.area univ).toReal ≤ areaConstant * K)
    (τ δ b : ℝ) (hτ : 0 < τ) (hb₀ : 0 < b) (hδ : δ < b)
    (hlen : ∀ i, H.length (κ i) ≤ δ)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, side i = {PlanarCut.childEnd (T.cut o) side i})
    (hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, PlanarCut.parentEnd (T.cut o) side i = root)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (hcompactSpectrum : IsCompact (univ : Set (OrbitSurface l.group)) →
      PartialSpectral.essentialRealSpectrum (ActualOperator.laplacian l.group hG) ∩ Iio (1 / 4 : ℝ) = ∅)
    :
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
    let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
    let kap := nativeRetainedConductance A T AC o X κ l p side b τ
    let mass := fun v : Fin (T.cut o).components =>
      (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
        ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
    let area := fun v : Fin (T.cut o).components => ((R v).model.surface.area univ).toReal
    let κedge := fun i : Fin k => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ 10 * areaConstant * K / (b * γ) ∧
      (∀ Λ : ℝ, Λ < 1 / 4 →
        let α := Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b))
        let bracket := α - Real.sqrt ((2 * K / τ + 4 * K * T₀) * Λ)
        0 < α → 0 < bracket →
        let N := ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ}
        let Bstar := (1 + Real.sqrt (2 * τ * T₀)) ^ 2
        (starPositiveCount m₀ m kap Λ : ℝ≥0∞) ≤ N ∧
          N ≤ (starPositiveCount m₀ m kap (Bstar * Λ / bracket ^ 2) : ℝ≥0∞)) ∧
      (∀ v, (1 - 3 * b / Real.pi) * area v ≤ mass v ∧ mass v ≤ area v) ∧
      (∀ i, δ ≤ b / 4 → H.length (κ i) / Real.pi ≤ κedge i ∧
        κedge i ≤ (H.length (κ i) / Real.pi) * (1 + 4 * δ / b)) := by
  have hb (i : Fin k) : H.length (κ i) < b := (hlen i).trans_lt hδ
  have hF : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c hmem
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hb i
  let areaBound := areaConstant * K
  let T₀ := 10 * areaBound / (b * γ)
  have hAreaBound : 0 ≤ areaBound := mul_nonneg hAreaConstant hK
  have hNativeArea (v : Fin (T.cut o).components) :
      ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v)) univ =
        (R v).model.surface.area univ :=
    SourceBranchArea.original_component_native_area A T AC Cuts o X κ hκ l v (p v) (hp v) (hY v)
  have hNativeAreaBound (i : Fin k) (hi :
      (T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) :
      nativeSideMass A T AC o X κ l p (side i) univ ≤ areaBound := by
    unfold nativeSideMass
    simp only [Set.preimage_univ]
    rw [Finset.sum_congr rfl (fun v _ => hNativeArea v)]
    exact ha i hi
  dsimp only
  refine ⟨T₀, by dsimp [T₀]; positivity, by dsimp [T₀, areaBound]; rw [mul_assoc], ?_, ?_, ?_⟩
  · intro Λ hΛ₄ hfirst hbracket
    exact actual_retained_star_spectral_count_sandwich_paper A T AC Cuts o X κ hκ l p hp hY
      side hside hgen root hrootpos K hK hdepth areaBound hAreaBound hNativeAreaBound τ b hτ hb₀ hb hsmall
      hiso hparent hG γ hγ hγ₁ hgap hcompactSpectrum Λ hΛ₄ hfirst hbracket
  · intro v
    let hf := source_lift_finite_area (B).surface hc l
    have hfinite := (finiteCutQuotientSurface l.group hf F HS HD (p v) (hp v)).finite_area
    rw [← hNativeArea v]
    exact ⟨actual_piece_trimmed_mass_real_lower l.group F HS HD (p v) (hp v) hf b hb₀.le hF hsmall,
      ENNReal.toReal_mono hfinite (measure_mono (subset_univ _))⟩
  · intro i hratio
    exact actual_trimming_conductance_error _ δ b (H.length_pos _) (hlen i) hratio

end WP.V5.Stage1.ActualLowSpaceJ

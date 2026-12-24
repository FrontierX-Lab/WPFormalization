import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWeakMass
import Papers.WP.Proof.Geometry.ActualCylinderTraceIdentification.ActualPrimitiveWeakTraceLimit

/-! The three Q.8 bounds on the original weak form domain and its physical outer circles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.Stage1.PruningCutTreeBasic

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean
open WP.V5.Spectral.GeneralCuspNorm WP.V5.DenseSpectral.ActualDualEnergy
open WP.V5.Stage1.ActualWeightedCoreTrace WP.V5.Stage1.OriginalNativeSidePairs
open WP.V5.Stage1.OriginalCollarEnergy

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance weakBoundsDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance weakBoundsFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀
  (physicalCut_simple A T AC o X κ hκ) (physicalCut_disjoint A T AC o X κ hκ)

/-- The three original weak cut-tree estimates, with the actual Sobolev
trace on both outer circles of every collar. -/
def OriginalWeakCutTreeBasicBounds
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (e : ∀ i, SameImageCompletionData (Q (p i) (hp i)) (R i))
    (b γ : ℝ) (f : OrbitSurface l.group → ℂ)
    (hf : MemLp f 2 (OrbitSurface.area l.group)) : Prop :=
    let q := originalCutClassEquiv A T AC o X κ hκ l
    let r := fun i => physicalTrimmingRadius (H.length (κ i)) b
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    let E := (weakEnergy l.group f).toReal
    ∃ (gₓ gᵧ : Fin k → Plane → ℂ) (qL qR : Fin k → ℝ → ℂ),
      (∀ i, hasCylinderH1Traces (-r i) (r i)
        (originalPrimitivePullback l.group (q i).val f) (gₓ i) (gᵧ i) (qL i) (qR i)) ∧
      let u := fun s : Fin k × Fin 2 =>
        ∫ t, (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
          then qL s.1 t else qR s.1 t) ∂circleMeasure
      ‖hf.toLp f‖ ^ 2 ≤ (1 + 4 * b) * (∑ i, m i * ‖a i‖ ^ 2) + (52 / γ) * E ∧
      (∑ s : Fin k × Fin 2, ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2) ≤
        (10 / (b * γ)) * E ∧
      (∑ i : Fin k, conductance (H.length (κ i)) (r i) *
        ‖u (i, 0) - u (i, 1)‖ ^ 2) ≤ E

set_option maxHeartbeats 2000000 in
/-- Q.8 with one identification of the actual collar slots for every weak
test function on the fixed cut. -/
theorem original_q8_on_weak_for_cut
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (b : ℝ) (hb₀ : 0 < b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ) :
    ∃ e : ∀ i, SameImageCompletionData (Q (p i) (hp i)) (R i),
      ∀ (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group)),
        weakEnergy l.group f < ⊤ →
        OriginalWeakCutTreeBasicBounds A T AC Cuts o X κ hκ l p hp e b γ f hf := by
  classical
  obtain ⟨e, hBasic⟩ := original_q8_on_smooth A T AC Cuts o X κ hκ l p hp hY b hb₀ hb hsmall
    hG γ hγ hγ₁ hgap
  refine ⟨e, fun f hf hE => ?_⟩
  unfold OriginalWeakCutTreeBasicBounds
  dsimp only
  have hform := ApprovedClassical.actual_form_dictionary l.group hG f hf
  have hE' : energy l.group hG (hf.toLp f) < ⊤ := by rw [hform]; exact hE
  obtain ⟨v, hv, _, hfinite, hL2, hError, hEnergy⟩ :=
    actual_original_finite_energy_compact_approximation l.group hG (hf.toLp f) hE'
  let r := fun i => physicalTrimmingRadius (H.length (κ i)) b
  let a := ambientCoreMeanMap A T AC o X κ l p hp b
  let obs := originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b
  let rad := originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b
  let q := originalCutClassEquiv A T AC o X κ hκ l
  have hlen (i : Fin k) : Classes.length l.group (q i).val = H.length (κ i) := by
    rw [show (q i).val = _ from originalCutClassEquiv_val A T AC o X κ hκ l i,
      primitiveEquiv_length, A.length_eq]
  have haxis (i : Fin k) := (PrimitiveTransport.mappedFiniteCut_simple (B).surface hc
    (B).curves l F₀ (physicalCut_simple A T AC o X κ hκ)) (q i).val (q i).property
  have hpos (i : Fin k) : 0 < r i := physicalTrimmingRadius_pos _ b
    (by rw [← hlen i]; exact Classes.length_pos l.group (q i).val) (hb i)
  have htr (i : Fin k) :
      ∃ (gx gy : Plane → ℂ) (qL qR : ℝ → ℂ),
        hasCylinderH1Traces (-r i) (r i) (originalPrimitivePullback l.group (q i).val f)
          gx gy qL qR ∧
        cylinderH1Converges (-r i) (r i)
          (fun j => originalPrimitivePullback l.group (q i).val (v j))
          (originalPrimitivePullback l.group (q i).val f) gx gy ∧
        ∀ x q₀, (x = -r i ∧ q₀ = qL ∨ x = r i ∧ q₀ = qR) →
          Tendsto (fun j => ∫ t, originalPrimitivePullback l.group (q i).val (v j) (x, t)
            ∂circleMeasure) atTop (𝓝 (∫ t, q₀ t ∂circleMeasure)) := by
    have hwidth : ∀ t ∈ Icc (-r i) (r i),
        |t| < Real.arsinh (1 / Real.sinh (Classes.length l.group (q i).val / 2)) := by
      intro t ht
      have hstandard := physical_trimming_outer_unit_lt_standard _ b
        (Classes.length_pos l.group (q i).val) (by rw [hlen i]; exact hb i) hsmall
      rw [hlen i] at hstandard ⊢
      exact (abs_le.mpr ht).trans_lt (by dsimp only [r]; linarith only [hstandard])
    exact originalPrimitive_strong_H1_traces_of_form_approximation l.group hG (q i).val
      (-r i) (r i) (haxis i) (by linarith [hpos i]) hwidth f hf v hv hL2 hError
  choose gx gy qL qR hTrace _hStrong hAve using htr
  let u := fun s : Fin k × Fin 2 => ∫ t,
    (if rad s = -r s.1 then qL s.1 t else qR s.1 t) ∂circleMeasure
  have hObs (s : Fin k × Fin 2) : Tendsto (fun j => obs (v j) s) atTop (𝓝 (u s)) := by
    have hsign : rad s = -r s.1 ∨ rad s = r s.1 := by
      dsimp only [rad, r]
      rw [original_catalog_radius_eq]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    change Tendsto (fun j => ∫ t, originalPrimitivePullback l.group (q s.1).val (v j)
      (rad s, t) ∂circleMeasure) atTop (𝓝 (u s))
    rcases hsign with hl | hr
    · have hu : u s = ∫ t, qL s.1 t ∂circleMeasure :=
        integral_congr_ae (Eventually.of_forall fun _ => ite_eq_left hl)
      rw [hu]
      exact hAve s.1 _ _ (Or.inl ⟨hl, rfl⟩)
    · have hn : rad s ≠ -r s.1 := by rw [hr]; linarith [hpos s.1]
      have hu : u s = ∫ t, qR s.1 t ∂circleMeasure :=
        integral_congr_ae (Eventually.of_forall fun _ => ite_eq_right hn)
      rw [hu]
      exact hAve s.1 _ _ (Or.inr ⟨hr, rfl⟩)
  have hMean (i : Fin (T.cut o).components) :
      Tendsto (fun j => a ((hv j).2.toLp (v j)) i) atTop (𝓝 (a (hf.toLp f) i)) :=
    (continuous_original_core_mean_of_trim_bounds A T AC o X κ hκ l
      p hp b hb₀ hb hsmall i).continuousAt.tendsto.comp hL2
  have hrealE : Tendsto (fun j => (energy l.group hG ((hv j).2.toLp (v j))).toReal) atTop
      (𝓝 (weakEnergy l.group f).toReal) := by
    rw [← hform]
    exact (ENNReal.continuousAt_toReal hE'.ne).tendsto.comp hEnergy
  refine ⟨gx, gy, qL, qR, hTrace,
    original_q8_weak_mass_bound A T AC Cuts o X κ hκ l p hp hY
      b hb₀ hb hsmall hG γ hγ hγ₁ hgap f hf hE, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (tendsto_finsetSum _ (fun s _ => ((hObs s).sub (hMean _)).norm.pow 2))
      (hrealE.const_mul (10 / (b * γ)))
      (Eventually.of_forall fun j => (hBasic (v j) (hv j) (hfinite j)).2.1)
  · exact le_of_tendsto_of_tendsto
      (tendsto_finsetSum _ (fun i _ => (((hObs (i, 0)).sub (hObs (i, 1))).norm.pow 2).const_mul
        (conductance (H.length (κ i)) (r i))))
      hrealE (Eventually.of_forall fun j => (hBasic (v j) (hv j) (hfinite j)).2.2)

/-- The pointwise weak Q.8 estimates with all physical trace witnesses. -/
theorem original_q8_on_weak
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (b : ℝ) (hb₀ : 0 < b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤) :
    let q := originalCutClassEquiv A T AC o X κ hκ l
    let r := fun i => physicalTrimmingRadius (H.length (κ i)) b
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    let E := (weakEnergy l.group f).toReal
    ∃ e : ∀ i, SameImageCompletionData (Q (p i) (hp i)) (R i),
    ∃ (gₓ gᵧ : Fin k → Plane → ℂ) (qL qR : Fin k → ℝ → ℂ),
      (∀ i, hasCylinderH1Traces (-r i) (r i)
        (originalPrimitivePullback l.group (q i).val f) (gₓ i) (gᵧ i) (qL i) (qR i)) ∧
      let u := fun s : Fin k × Fin 2 =>
        ∫ t, (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
          then qL s.1 t else qR s.1 t) ∂circleMeasure
      ‖hf.toLp f‖ ^ 2 ≤ (1 + 4 * b) * (∑ i, m i * ‖a i‖ ^ 2) + (52 / γ) * E ∧
      (∑ s : Fin k × Fin 2, ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2) ≤
        (10 / (b * γ)) * E ∧
      (∑ i : Fin k, conductance (H.length (κ i)) (r i) *
        ‖u (i, 0) - u (i, 1)‖ ^ 2) ≤ E := by
  obtain ⟨e, h⟩ := original_q8_on_weak_for_cut A T AC Cuts o X κ hκ l
    p hp hY b hb₀ hb hsmall hG γ hγ hγ₁ hgap
  exact ⟨e, h f hf hE⟩

end WP.V5.Stage1.PruningCutTreeBasic

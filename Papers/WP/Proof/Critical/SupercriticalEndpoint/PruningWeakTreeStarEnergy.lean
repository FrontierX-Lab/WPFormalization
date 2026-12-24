import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWeakBounds
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarEnergy
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningComponentVariance
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarWindow

/-! The original weak trace bounds feed the physical tree and star
energies of (Q.12) and (Q.13), and the mass comparisons of (Q.10) and (Q.11). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
universe u v w z

namespace WP.V5.Stage1.PruningCutTreeBasic

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.PruningTreeEnergy
open WP.V5.Spectral.GeneralCuspNorm WP.V5.Stage1.OriginalNativeSidePairs
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.PruningComponentMass
open WP.V5.Stage1.PruningAttachment WP.V5.Spectral.ComplexStar
open WP.RandomGeometry.PlanarCut WP.V5.Stage1.PruningRetainedStarWindow

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance weakEnergyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance weakEnergyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

/-- (Q.12) on the weak form domain, with the exact original trimmed means
    and all original edges. The factor `1 + δ / (b * γ)` remains explicit. -/
theorem original_tree_energy_le_on_weak
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (b δ γ : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (htrim : δ ≤ b/4) (hlen : ∀ i, H.length (κ i) ≤ δ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤) :
    let E := (weakEnergy l.group f).toReal
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    (∑ i, conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b) *
      ‖a ((T.cut o).edgeVertex (i, 1)) - a ((T.cut o).edgeVertex (i, 0))‖ ^ 2) ≤
      40 * (1 + δ / (b * γ)) * E := by
  have hShort (i : Fin k) : H.length (κ i) < b := by linarith [hlen i]
  obtain ⟨e,gx,gy,qL,qR,_,hB⟩ := original_q8_on_weak A T AC Cuts o X κ hκ l
    p hp hY b hb hShort hsmall hG γ hγ hγ₁ hgap f hf hE
  let r (i : Fin k) := physicalTrimmingRadius (H.length (κ i)) b
  let obs (s : Fin k × Fin 2) := ∫ t,
    (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
      then qL s.1 t else qR s.1 t) ∂circleMeasure
  exact physical_cut_tree_energy_le (T.cut o)
    (ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)) obs (H.length ∘ κ) δ b γ
    (weakEnergy l.group f).toReal
    hδ hb hγ ENNReal.toReal_nonneg htrim (fun i => H.length_pos (κ i)) hlen hB.2.2 hB.2.1

/-- (Q.13) for any weak finite-energy function on the same original cut.
    The retained star uses the actual core means and the same Gram as Q.7.
    Both physical outer-circle observations come from the Q.8 Sobolev traces. -/
theorem original_retained_star_energy_le_on_weak
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (b δ γ τ K : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hτ : 0 < τ) (hK : 0 ≤ K) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (htrim : δ ≤ b/4) (hlen : ∀ i, H.length (κ i) ≤ δ)
    (harea : ∀ i, (∑ v ∈ side i, (R v).model.surface.area univ) ≤ ENNReal.ofReal (2 * Real.pi * K))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤) :
    let E := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
    let component := componentIndex (T.cut o) side E
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    let c := fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
    let L := originalAttachmentGramNorm (T.cut o) side E component m c
    let A₀ := 40 * (1 + δ / (b * γ))
    (∀ i ∈ E, ∀ j ∈ E, ¬ side i ⊂ side j) →
      complexStarEnergy (nativeRetainedConductance A T AC o X κ l p side b τ)
        (componentAverage component m a) ≤
          (1 + Real.sqrt (2 * ((2 * Real.pi * K * τ) * (10 / (b * γ)))) +
            Real.sqrt (A₀ * L)) ^ 2 * (weakEnergy l.group f).toReal := by
  have hShort (i : Fin k) : H.length (κ i) < b := by linarith [hlen i]
  obtain ⟨e,gx,gy,qL,qR,_,hB⟩ := original_q8_on_weak A T AC Cuts o X κ hκ l
    p hp hY b hb hShort hsmall hG γ hγ hγ₁ hgap f hf hE
  let r (i : Fin k) := physicalTrimmingRadius (H.length (κ i)) b
  let obs (s : Fin k × Fin 2) := ∫ t,
    (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
      then qL s.1 t else qR s.1 t) ∂circleMeasure
  exact original_retained_star_energy_le_from_observation_bounds A T AC Cuts o X κ hκ l
    p hp hY side hside root hroot b δ γ τ K hb hδ hγ hτ hK hsmall htrim hlen harea
    (ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)) obs
    (weakEnergy l.group f).toReal ENNReal.toReal_nonneg hB.2.2 hB.2.1

/-- On one original weak function, (Q.9) controls its trimmed mass and
    (Q.10) controls the simultaneous high-component variance. -/
theorem original_retained_component_variance_le_on_weak
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (depth : ℝ) (hdepth : ∀ v (q : (graph (T.cut o)).Walk root v), q.IsPath →
      (q.length : ℝ) ≤ depth)
    (b γ τ K : ℝ) (hb : 0 < b) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hτ : 0 < τ) (hK : 0 ≤ K) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hlen : ∀ i, H.length (κ i) < b)
    (harea : ∀ i, (∑ v ∈ side i, (R v).model.surface.area univ) ≤ ENNReal.ofReal (2 * Real.pi * K))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤) :
    let retained := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
    let c := componentIndex (T.cut o) side retained
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    let E := (weakEnergy l.group f).toReal
    (∀ i ∈ retained, ∀ j ∈ retained, ¬ side i ⊂ side j) →
      ((∑ h, ∑ v ∈ Finset.univ.filter (fun v => c v = h),
        m v * ‖a v - componentAverage c m a h‖ ^ 2) ≤
          depth * (2 / τ + 4 * (2 * Real.pi * K) * (10 / (b * γ))) * E) ∧
      ‖hf.toLp f‖ ^ 2 ≤ (1 + 4 * b) * (∑ v, m v * ‖a v‖ ^ 2) + (52 / γ) * E := by
  obtain ⟨e,gx,gy,qL,qR,_,hB⟩ := original_q8_on_weak A T AC Cuts o X κ hκ l
    p hp hY b hb hlen hsmall hG γ hγ hγ₁ hgap f hf hE
  let r (i : Fin k) := physicalTrimmingRadius (H.length (κ i)) b
  let obs (s : Fin k × Fin 2) := ∫ t,
    (if originalCatalogRadius A T AC Cuts o X κ hκ l p hp e b s = -r s.1
      then qL s.1 t else qR s.1 t) ∂circleMeasure
  dsimp only
  intro hnest
  refine ⟨?_, hB.1⟩
  exact original_retained_component_variance_le_from_observation_bounds A T AC Cuts o X κ hκ l
    p hp hY side hside root hroot depth hdepth b γ τ K hb hτ hK hsmall hlen harea
    (ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)) obs
    (weakEnergy l.group f).toReal hB.2.2 hB.2.1 hnest

/-- (Q.11) on the original weak form domain, with the Rayleigh bound on
    the given function. The star mass uses the literal retained cut. -/
theorem original_retained_star_mass_lower_on_weak
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (R i).point '' intrinsicInterior (R i).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (depth : ℝ) (hdepth : ∀ v (q : (graph (T.cut o)).Walk root v), q.IsPath →
      (q.length : ℝ) ≤ depth)
    (b γ τ K Λ : ℝ) (hb : 0 < b) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hτ : 0 < τ) (hK : 0 ≤ K) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hlen : ∀ i, H.length (κ i) < b)
    (harea : ∀ i, (∑ v ∈ side i, (R v).model.surface.area univ) ≤ ENNReal.ofReal (2 * Real.pi * K))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group))
    (hE : weakEnergy l.group f < ⊤)
    (hΛ : (weakEnergy l.group f).toReal ≤ Λ * ‖hf.toLp f‖ ^ 2) :
    let retained := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
    let c := componentIndex (T.cut o) side retained
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)
    (∀ i ∈ retained, ∀ j ∈ retained, ¬ side i ⊂ side j) →
      ((1 - 400 * Λ / γ) / (1 + 400 * b) -
        400 * depth * Λ * (τ⁻¹ + K / (b * γ))) * ‖hf.toLp f‖ ^ 2 ≤
        complexStarMass (nativeRetainedRootMass A T AC o X κ l p side b τ)
          (nativeRetainedLeafMass A T AC o X κ l p side b τ) (componentAverage c m a) := by
  classical
  dsimp only
  intro hnest
  have hbF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlen i
  have hdepth₀ : 0 ≤ depth := (Nat.cast_nonneg _).trans
    (WP.V5.Stage1.PruningComponentVariance.root_side_count_le_path_depth (T.cut o)
      side hside (T.cut_connected o) root hroot depth hdepth root)
  obtain ⟨hvar,hmass⟩ := original_retained_component_variance_le_on_weak A T AC Cuts o X κ hκ l
    p hp hY side hside root hroot depth hdepth b γ τ K hb hγ hγ₁ hτ hK hsmall hlen
    harea hG hgap f hf hE hnest
  exact original_retained_star_mass_lower_from_bounds A T AC Cuts o X κ hκ l p hp side b τ
    hY root hbF hside hroot hnest
    (ambientCoreMeanMap A T AC o X κ l p hp b (hf.toLp f)) (‖hf.toLp f‖ ^ 2)
    (weakEnergy l.group f).toReal γ depth K Λ hb hγ hdepth₀ hτ hK ENNReal.toReal_nonneg
    hmass hvar hΛ

end WP.V5.Stage1.PruningCutTreeBasic

import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningOriginalAttachments
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarLower
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningTreeEnergy

/-! Q.13 for exactly the star and the component labels used by Q.14. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.PruningRetainedGoodEvent
open WP.V5.Stage1.PruningComponentMass WP.V5.Spectral.ComplexStar

/-- The comparison energy is on the same star as the lower trial bound,
allowing multiple original pieces on either side of a retained edge. -/
theorem retained_star_component_energy_le {n r : ℕ} (D : MulticurveCutData n r)
    (U : Fin r → Finset (Fin D.components)) (E : Finset (Fin r))
    (hside : ∀ e, D.IsSide e (U e)) (hconn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hnest : ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f)
    (m : Fin D.components → ℝ) (a : Fin D.components → ℂ) (hm : ∀ v, 0 < m v)
    (κ : Fin r → ℝ) (hκ : ∀ e, 0 < κ e) (p : Fin r × Fin 2 → ℂ)
    (A K T energy : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) (hE : 0 ≤ energy)
    (hretained : ∀ e ∈ E, κ e ≤ K)
    (hcollar : (∑ e, κ e * ‖p (e, 0) - p (e, 1)‖ ^ 2) ≤ energy)
    (htrace : (∑ s, ‖p s - a (D.edgeVertex s)‖ ^ 2) ≤ T * energy)
    (htree : (∑ e, κ e * ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2) ≤ A * energy) :
    let component := componentIndex D U E
    let L := originalAttachmentGramNorm D U E component m κ
    complexStarEnergy (fun i => κ (selectedEdge E i)) (componentAverage component m a) ≤
      (1 + Real.sqrt (2 * (K * T)) + Real.sqrt (A * L)) ^ 2 * energy := by
  classical
  dsimp only
  let C := componentIndex D U E
  have hdisj := disjoint_retained_sides D U E hside root (fun e _ => hroot e) hnest
  have hsame (v w : Fin D.components) (h : C v = C w) (e : Fin r) (he : e ∈ E) :
      v ∈ U e ↔ w ∈ U e :=
    (componentIndex_eq_iff_same_side D U E hdisj).mp h e he
  have hm' (v : Fin D.components) : 0 < ∑ w ∈ Finset.univ.filter (fun w => C w = C v), m w :=
    (hm v).trans_le (Finset.single_le_sum (fun w _ => (hm w).le) (by simp))
  have hbound := original_component_mean_energy_le D U E C hside hconn root hroot hsame m a hm'
    κ hκ p A K T energy hA hK hT hE hretained hcollar htrace htree
  dsimp only at hbound
  apply le_trans (le_of_eq ?_) hbound
  unfold complexStarEnergy
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ := componentIndex_retained_endpoints D U E hside hdisj i
  · rw [show C (D.edgeVertex (selectedEdge E i, 0)) = none from h₀,
      show C (D.edgeVertex (selectedEdge E i, 1)) = some i from h₁, norm_sub_rev]
  · rw [show C (D.edgeVertex (selectedEdge E i, 0)) = some i from h₀,
      show C (D.edgeVertex (selectedEdge E i, 1)) = none from h₁]

end WP.V5.Stage1.PruningAttachment

namespace WP.V5.Stage1.PruningCutTreeBasic

open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.ActualNativeCoreTrace
open WP.V5.Stage1.PruningAttachment WP.V5.Stage1.PruningComponentMass
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.SourceBranchArea
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.NativeRetainedStar WP.V5.Spectral.ComplexStar
open scoped UpperHalfPlane MatrixGroups

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "M" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance starEnergyDiscrete : DiscreteTopology l.group := source_lift_discrete (M).surface l
local instance starEnergyFree : IsCancelSMul l.group ℍ := source_lift_free (M).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece M hc l F₀ HS₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

set_option maxHeartbeats 1800000 in
/-- The actual Q.13 comparison only uses the two original collar bounds
    and the trimmed geometry. It applies to smooth and weak observations. -/
theorem original_retained_star_energy_le_from_observation_bounds
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage M hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (b δ γ τ K : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (htrim : δ ≤ b / 4) (hlen : ∀ i, H.length (κ i) ≤ δ)
    (harea : ∀ i, (∑ v ∈ side i, (R v).model.surface.area univ) ≤
      ENNReal.ofReal (2 * Real.pi * K))
    (a : Fin (T.cut o).components → ℂ) (u : Fin k × Fin 2 → ℂ) (energy : ℝ) (hE : 0 ≤ energy)
    (hcollar : (∑ i, conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b) *
      ‖u (i, 0) - u (i, 1)‖ ^ 2) ≤ energy)
    (htrace : (∑ s, ‖u s - a ((T.cut o).edgeVertex s)‖ ^ 2) ≤ (10 / (b * γ)) * energy) :
    let E := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
    let component := componentIndex (T.cut o) side E
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let c := fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
    let L := originalAttachmentGramNorm (T.cut o) side E component m c
    let A₀ := 40 * (1 + δ / (b * γ))
    (∀ i ∈ E, ∀ j ∈ E, ¬ side i ⊂ side j) →
      complexStarEnergy (nativeRetainedConductance A T AC o X κ l p side b τ)
        (componentAverage component m a) ≤
          (1 + Real.sqrt (2 * ((2 * Real.pi * K * τ) * (10 / (b * γ)))) +
            Real.sqrt (A₀ * L)) ^ 2 * energy := by
  dsimp only
  classical
  intro hnest
  let E := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
  let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
  let c := fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
  let hs := PrimitiveTransport.mappedFiniteCut_simple (M).surface hc (M).curves l F₀ HS₀
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (M).surface hc (M).curves l F₀ HD₀
  let finite := source_lift_finite_area (M).surface hc l
  have hlen' (i : Fin k) : H.length (κ i) < b := by linarith [hlen i]
  have hF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hd'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change Classes.length l.group (primitiveEquiv (M).surface hc (M).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlen' i
  have hm (i : Fin (T.cut o).components) : 0 < m i := by
    rw [show m i = _ from nativeMaskedMeasure_mass A T AC o X κ l p b i]
    have ha := actual_piece_trimmed_mass_pos l.group F hs hd (p i) (hp i) finite b hb.le hF hsmall
    exact ENNReal.toReal_pos ha.ne' (ne_top_of_le_ne_top
      (finiteCutQuotientSurface l.group finite F hs hd (p i) (hp i)).finite_area
      (measure_mono (subset_univ _)))
  have hc' (i : Fin k) : 0 < c i := div_pos (H.length_pos _)
    (fullResistance_pos _ (physicalTrimmingRadius_pos _ b (H.length_pos _) (hlen' i)))
  have hretained (i : Fin k) (hi : i ∈ E) : c i ≤ 2 * Real.pi * K * τ := by
    let W := nativeSideMass A T AC o X κ l p (side i) (actualTrimmedAmbient l.group F b)
    have hW : 0 < W ∧ c i / W ≤ τ := (Finset.mem_filter.mp hi).2
    have hbound : W ≤ 2 * Real.pi * K := by
      rw [← ENNReal.toReal_ofReal (show 0 ≤ 2 * Real.pi * K by positivity)]
      apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
      refine le_trans (Finset.sum_le_sum (fun v _ => measure_mono (subset_univ _))) ?_
      rw [Finset.sum_congr rfl (fun v _ => original_component_native_area
        A T AC Cuts o X κ hκ l v (p v) (hp v) (hY v))]
      exact harea i
    exact ((div_le_iff₀ hW.1).mp hW.2).trans (by
      simpa only [mul_comm τ] using mul_le_mul_of_nonneg_left hbound hτ.le)
  exact retained_star_component_energy_le (T.cut o) side E hside (T.cut_connected o) root hroot
    hnest m a hm c hc' u (40 * (1 + δ / (b * γ))) (2 * Real.pi * K * τ) (10 / (b * γ)) energy
    (by positivity) (by positivity) (by positivity) hE hretained hcollar htrace
    (WP.V5.Stage1.PruningTreeEnergy.physical_cut_tree_energy_le (T.cut o) a u (H.length ∘ κ)
      δ b γ energy hδ hb hγ hE htrim (fun i => H.length_pos (κ i)) hlen hcollar htrace)

set_option maxHeartbeats 1800000 in
-- The physical mass positivity and the tree and star estimates use the same native cut.
/-- Q.13 with the original Q.9 observations, Q.12 tree energy, and
the exact masses, conductances and component means of the retained star. -/
theorem original_retained_star_energy_le_from_basic
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage M hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (e : ∀ c, SameImageCompletionData (Q (p c) (hp c)) (R c))
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i))
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ side i)
    (b δ γ τ K : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hτ : 0 < τ) (hK : 0 ≤ K)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (htrim : δ ≤ b / 4) (hlen : ∀ i, H.length (κ i) ≤ δ)
    (harea : ∀ i, (∑ v ∈ side i, (R v).model.surface.area univ) ≤
      ENNReal.ofReal (2 * Real.pi * K))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (f : OrbitSurface l.group → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable l.group f)
    (hbasic : OriginalCutTreeBasicBounds A T AC Cuts o X κ hκ l p hp e b γ hG f hf) :
    let E := retainedSourceEdges A T AC o X κ l p side (actualTrimmedAmbient l.group F b) b τ
    let component := componentIndex (T.cut o) side E
    let m := fun i => (nativeMaskedMeasure A T AC o X κ l p b i).real univ
    let a := ambientCoreMeanMap A T AC o X κ l p hp b (hf.2.toLp f)
    let c := fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)
    let L := originalAttachmentGramNorm (T.cut o) side E component m c
    let A₀ := 40 * (1 + δ / (b * γ))
    let energy := (WP.V5.DenseSpectral.ActualDualEnergy.energy l.group hG (hf.2.toLp f)).toReal
    (∀ i ∈ E, ∀ j ∈ E, ¬ side i ⊂ side j) →
      complexStarEnergy (nativeRetainedConductance A T AC o X κ l p side b τ)
        (componentAverage component m a) ≤
          (1 + Real.sqrt (2 * ((2 * Real.pi * K * τ) * (10 / (b * γ)))) +
            Real.sqrt (A₀ * L)) ^ 2 * energy := by
  exact original_retained_star_energy_le_from_observation_bounds A T AC Cuts o X κ hκ l
    p hp hY side hside root hroot b δ γ τ K hb hδ hγ hτ hK hsmall htrim hlen harea
    (ambientCoreMeanMap A T AC o X κ l p hp b (hf.2.toLp f))
    (originalEndpointObservation A T AC Cuts o X κ hκ l p hp e b f)
    _ ENNReal.toReal_nonneg hbasic.2.2 hbasic.2.1

end WP.V5.Stage1.PruningCutTreeBasic

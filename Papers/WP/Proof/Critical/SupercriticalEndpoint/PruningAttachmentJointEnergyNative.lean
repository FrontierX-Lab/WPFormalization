import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentJointEnergy
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentIntrinsic

/-! Exact simultaneous energy representatives for Q.7 on the same
complete, physically trimmed original cut used in the WP expectation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Matrix Matrix.Norms.L2Operator
universe u v w z

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.PruningAttachmentDual WP.V5.Stage1.PruningRetainedStarLower
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningCutTreeBasic WP.V5.Stage1.SourceBranchArea WP.V5.EndpointCuts
open WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.OriginalNativeMassPartition

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (γ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X γ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "D" => T.cut o
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance jointEnergyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance jointEnergyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X γ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X γ ho)

/-- On the original Q.7 good event, the Borel complete-layout observable
    is the norm of the full Gram matrix of the actual trimmed means.
    The representatives evaluate both attachment endpoints on the very
    same high-edge energy space, giving each off-diagonal entry. -/
theorem complete_pruning_attachment_gram_has_exact_joint_energy_representers
    (hg : 1 ≤ g) (b δ τ : ℝ) (hb : 0 < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hδ : δ ≤ b/4)
    (hcard : (pruningWaists (H := H) X δ).card = r)
    (hplan : ∀ i, ∃ S, (D).PlanarSide i S) (hlen : ∀ i, H.length (γ i) ≤ δ)
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model) :
    let U := orbitPlanarSides D
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X γ l p U K b τ
    let component := componentIndex D U E
    let m := fun i => (nativeMaskedMeasure A T AC o X γ l p b i).real univ
    let c := fun i => conductance (H.length (γ i)) (physicalTrimmingRadius (H.length (γ i)) b)
    ((∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) ∧
      (OrbitSurface.area l.group K).toReal / 2 ≤ nativeRetainedRootMass A T AC o X γ l p U b τ) →
    ∃ z : Fin E.card → Fin (D).components → ℝ,
      (∀ i a, originalAttachmentEvaluation D E component m a i =
        ∑ e : {e : Fin r // e ∉ E}, ((c e.val * rootedJump D U (z i) e.val : ℝ) : ℂ) *
          (a (childEnd D U e.val) - a (parentEnd D U e.val))) ∧
      originalAttachmentGramNorm D U E component m c = representedAttachmentGramNorm D U E c z ∧
      completePruningAttachmentGram T δ b τ X =
        ENNReal.ofReal (representedAttachmentGramNorm D U E c z) := by
  classical
  intro U K E component m c hGood
  have hU (i : Fin r) : (D).IsSide i (U i) ∧ (D).SideGenus (U i) 0 := by
    obtain ⟨S,V,hs,hgV,_⟩ := hplan i
    exact orbitPlanarSides_isSide D i ⟨V,hs,hgV⟩
  have hs (i : Fin r) := (hU i).1
  have hgen (i : Fin r) := (hU i).2
  obtain ⟨root,hRootGen,_⟩ := exists_unique_genus_root D hg (T.cut_connected o)
    (T.cut_euler o) (fun i => ⟨U i,hs i,hgen i⟩)
  have hroot (i : Fin r) : root ∉ U i := root_not_mem_planar_side D (T.cut_connected o)
    (fun j => ⟨U j,hs j⟩) root (by omega) i (U i) (hs i) (hgen i)
  have hdj := disjoint_retained_sides D U E hs root (fun i _ => hroot i) hGood.1
  have hSame (v w : Fin (D).components) (he : component v = component w) (i : Fin r) (hi : i ∈ E) :
      v ∈ U i ↔ w ∈ U i :=
    (componentIndex_eq_iff_same_side D U E hdj).mp he i hi
  have hℓ (i : Fin r) : H.length (γ i) < b := by linarith [hlen i]
  have hF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (γ i))) < b
    rw [primitiveEquiv_length,A.length_eq]
    exact hℓ i
  let hsimple := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀
    (physicalCut_simple A T AC o X γ ho)
  let hdis := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀
    (physicalCut_disjoint A T AC o X γ ho)
  let hfinite := source_lift_finite_area (B).surface hc l
  have hm (i : Fin (D).components) : 0 < m i := by
    rw [show m i = _ from nativeMaskedMeasure_mass A T AC o X γ l p b i]
    have ha := actual_piece_trimmed_mass_pos l.group F hsimple hdis (p i) (hp i) hfinite b hb.le hF hsmall
    exact ENNReal.toReal_pos ha.ne' (ne_top_of_le_ne_top
      (finiteCutQuotientSurface l.group hfinite F hsimple hdis (p i) (hp i)).finite_area
      (measure_mono (subset_univ _)))
  have hmComp (v : Fin (D).components) :
      0 < ∑ w ∈ Finset.univ.filter (fun w => component w = component v), m w :=
    (hm v).trans_le (Finset.single_le_sum (fun w _ => (hm w).le) (by simp))
  have hcPos (i : Fin r) : 0 < c i := div_pos (H.length_pos _)
    (fullResistance_pos _ (physicalTrimmingRadius_pos _ b (H.length_pos _) (hℓ i)))
  obtain ⟨z,hEval,hGram⟩ := original_attachment_gram_has_exact_energy_representers
    D U E component hs (T.cut_connected o) root hroot hSame m hmComp c hcPos
  refine ⟨z,hEval,hGram,?_⟩
  rw [completePruningAttachmentGram_eq_of_complete T A AC Cuts X l hg δ b τ hb.le hsmall hδ
      o γ ho hcard hplan hlen,
    pruningAttachmentGramValue_eq_nativeCutAttachmentGram T A AC Cuts o X γ ho l
      hg p hp hY U hs hgen b τ hsmall hℓ]
  change ENNReal.ofReal (if (∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) ∧
    (OrbitSurface.area l.group K).toReal / 2 ≤ nativeRetainedRootMass A T AC o X γ l p U b τ then
      originalAttachmentGramNorm D U E component m c else 0) = _
  rw [ite_eq_left hGood,hGram]

end WP.V5.Stage1.PruningAttachment

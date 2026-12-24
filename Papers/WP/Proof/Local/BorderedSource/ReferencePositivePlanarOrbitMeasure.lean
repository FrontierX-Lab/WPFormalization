import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitCount
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Local.BorderedSource.ReferenceCuspCoordinates
import Papers.WP.Proof.Local.CutTree.Components
import Papers.WP.Proof.Local.CuspLabels.Labels
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAllocation

/-! The fixed-external-length specialization of the ordinary Mirzakhani
one-curve unfolding is a precisely stated external input. Its test is the
actual geometric word orbit and its measure is the original FN source.
The pullback to the original WP slice and physical cutoff are proved here. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Topology
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.WPSource
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.RandomGeometry (activeBoundaryLengths)
open WP.V5.Stage1.PruningAttachment

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc}
  {a l : ℕ} {hs : WP.Stable 0 (a+l+1)}
  {S : ClassicalWPTypeSource B₀ 0 (a+l+1) hs}
  (D : ClassicalBorderedTypeSource S)

/-- A witness to the ordinary type of one separating reference geodesic.
The two connected shores are labelled by their literal cusp classes and
by the actual inherited positive cuff. A single point in the slice
suffices to specify this topological type. -/
def HasPositivePlanarReferenceSplit
    (L : ℝ) (hL : 0 < L) (b : PSLAxis S.reference.val)
    (I : Finset (Fin (a+l))) : Prop :=
  let x : Fin 1 → ℝ := fun _ => L
  ∃ (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral (carrierBoundaryLengths (a+l) x))
      (α : PSLAxis (BorderedWP.markedImage ρ)),
      α.deck = markedReferenceDeckEquiv ρ b.deck ∧
      let Γ := BorderedWP.markedImage ρ
      let p := markedReferenceDeckEquiv ρ (S.referencePeripheral.generator (Fin.natAdd (a+l) (0 : Fin 1)))
      let cut : Fin 1 → PSLAxis Γ := fun _ => α
      IsSimpleCut Γ cut ∧
      ∃ (c : Vertex Γ cut) (r : CutPoint Γ cut),
        r.val ∈ axisSet (p : PSL2) ∧
        downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c ∧
        ∀ j : Fin (a+l), j ∈ I ↔
          downstairsComponent Γ cut (cuspVertex Γ cut (markedCuspPeripherals (fun _ => hL) ρ) j) =
            downstairsComponent Γ cut c

/-- Classical, unnormalized one-orbit identity on each prescribed positive
external length. The coefficient is one for the labelled genus-zero cut:
both shores are distinguished by the inherited cuff, and there is no handle.
This Prop records an external theorem's exact type and has no assumed
inhabitant. Its arguments contain no physical area or pruning statistics. -/
def ClassicalFixedPositivePlanarOrbitIntegration : Prop :=
  1 ≤ a → 2 ≤ l →
  ∀ (L : ℝ) (hL : 0 < L) (b : PSLAxis S.reference.val)
    (I : Finset (Fin (a+l))), I.card = l → HasPositivePlanarReferenceSplit (S:=S) L hL b I →
    ∀ (F : ℝ → ℝ≥0∞), Measurable F →
    let x : Fin 1 → ℝ := fun _ => L
    let L₀ := carrierBoundaryLengths (a+l) x
    let h₀ := carrier_lengths_nonnegative (a+l) x (fun _ => hL)
    let W := referenceOrbitLengthTest (L:=L₀) S.markingGroup b.deck F
    Measurable W ∧
      (∫⁻ X, W X ∂D.family.measure L₀ h₀) =
        ∫⁻ t in Ioi (0:ℝ), F t * ENNReal.ofReal (
          wpVolume G 0 (a+2) (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]) *
          wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) * t)

/-- On the same original fixed-length WP measure, every Borel closed cutoff
from above has the exact unnormalized one-orbit physical kernel. -/
theorem fixed_positive_planar_reference_orbit_cutoff_original_WP
    (U : ClassicalFixedPositivePlanarOrbitIntegration D)
    (ha : 1 ≤ a) (hl : 2 ≤ l) (L : ℝ) (hL : 0 < L)
    (b : PSLAxis S.reference.val) (I : Finset (Fin (a+l))) (hI : I.card = l)
    (hSplit : HasPositivePlanarReferenceSplit (S:=S) L hL b I)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) (δ : ℝ) :
    let x : Fin 1 → ℝ := fun _ => L
    let L₀ := carrierBoundaryLengths (a+l) x
    let h₀ := carrier_lengths_nonnegative (a+l) x (fun _ => hL)
    let W := referenceOrbitLengthTest S.markingGroup b.deck ((Iic δ).indicator F) ∘
      (D.toOriginal L₀ h₀).symm
    Measurable W ∧
      (∫⁻ X, W X ∂G.wpMeasure 0 (a+l+1) L₀) =
        ∫⁻ t in Ioc 0 δ, F t * ENNReal.ofReal (
          wpVolume G 0 (a+2) (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]) *
          wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) * t) := by
  dsimp only
  let x : Fin 1 → ℝ := fun _ => L
  let L₀ := carrierBoundaryLengths (a+l) x
  let h₀ := carrier_lengths_nonnegative (a+l) x (fun _ => hL)
  let E := D.toOriginal L₀ h₀
  let W₀ := referenceOrbitLengthTest (L:=L₀) S.markingGroup b.deck ((Iic δ).indicator F)
  obtain ⟨hW₀,hₐ⟩ := U ha hl L hL b I hI hSplit ((Iic δ).indicator F)
    (hF.indicator measurableSet_Iic)
  have hW : Measurable (W₀ ∘ E.symm) := hW₀.comp E.symm.measurable
  refine ⟨hW,?_⟩
  have hMap := D.source_lintegral L₀ h₀ (W₀ ∘ E.symm) hW
  change (∫⁻ X, W₀ (E.symm (E X)) ∂D.family.measure L₀ h₀) =
    ∫⁻ X, (W₀ ∘ E.symm) X ∂G.wpMeasure 0 (a+l+1) L₀ at hMap
  simp only [MeasurableEquiv.symm_apply_apply] at hMap
  change (∫⁻ X, (W₀ ∘ E.symm) X ∂G.wpMeasure 0 (a+l+1) L₀) = _
  rw [← hMap,hₐ]
  let K (t : ℝ) := ENNReal.ofReal (
    wpVolume G 0 (a+2) (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]) *
    wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) * t)
  have hCut : (fun t => (Iic δ).indicator F t * K t) =
      (Iic δ).indicator (fun t => F t * K t) := by
    funext t
    by_cases ht : t ∈ Iic δ <;> simp [ht]
  change (∫⁻ t in Ioi (0:ℝ), (Iic δ).indicator F t * K t) =
    ∫⁻ t in Ioc 0 δ, F t * K t
  have hWindow : Iic δ ∩ Ioi (0:ℝ) = Ioc 0 δ := by
    ext t
    exact and_comm
  rw [hCut,lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,hWindow]

/-- The ordinary one-curve law gives the full normalized reference-word
sum over all labelled allocations. The original moduli source and both
daughter WP volumes are retained throughout. -/
theorem fixed_positive_planar_allocated_orbit_sum_original_WP
    (U : ClassicalFixedPositivePlanarOrbitIntegration D)
    (ha : 1 ≤ a) (hl : 2 ≤ l) (L : ℝ) (hL : 0 < L) (δ : ℝ)
    (b : {I : Finset (Fin (a+l)) // I.card = l} → PSLAxis S.reference.val)
    (hSplit : ∀ I, HasPositivePlanarReferenceSplit (S:=S) L hL (b I) I.val)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let x : Fin 1 → ℝ := fun _ => L
    let L₀ := carrierBoundaryLengths (a+l) x
    let h₀ := carrier_lengths_nonnegative (a+l) x (fun _ => hL)
    let μ := G.wpMeasure 0 (a+l+1) L₀
    let W (X : G.Moduli 0 (a+l+1) L₀) :=
      ∑ I : {I : Finset (Fin (a+l)) // I.card = l},
        referenceOrbitLengthTest S.markingGroup (b I).deck ((Iic δ).indicator F)
          ((D.toOriginal L₀ h₀).symm X)
    Measurable W ∧
      (∫⁻ X, W X ∂(μ univ)⁻¹ • μ) =
        ∫⁻ t in Ioc 0 δ, F t * ENNReal.ofReal (planarCapWPAllocationRatio G a l L t * t) := by
  classical
  dsimp only
  exact fixed_cap_normalized_lintegral_of_labelled_orbit_integrals G a l ha hl L δ hL F _
    (fun I => (fixed_positive_planar_reference_orbit_cutoff_original_WP D U ha hl
      L hL (b I) I.val I.property (hSplit I) F hF δ).1)
    (fun I => (fixed_positive_planar_reference_orbit_cutoff_original_WP D U ha hl
      L hL (b I) I.val I.property (hSplit I) F hF δ).2)

end WP.V5.Local.BorderedSource

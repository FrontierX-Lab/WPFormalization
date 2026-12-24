import Papers.WP.Proof.Local.GenuineCutModuli.ActualPantsStarCentralMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeStableBoundaryRelabel

/-! Ordered boundary relabelling on the actual WP slices with the same marked image. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ} (st : Stable g n)

local notation "R" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral
local notation "B" => J.typeSource g n st

/-- The measured map remembers every peripheral generator on the same core. -/
def labelledSliceRelabelling (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ e : G.Moduli g n L ≃ᵐ G.Moduli g n (L ∘ σ),
    MeasurePreserving e (G.wpMeasure g n L) (G.wpMeasure g n (L ∘ σ)) ∧
    ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ (τ : BorderedWP.MarkedRepresentation P (L ∘ σ)) (d : MulAut (Deck (R).val)),
      e ((B).toOriginal L hL (BorderedWP.toModuli ρ)) =
        (B).toOriginal _ (fun i => hL (σ i)) (BorderedWP.toModuli τ) ∧
      (BorderedWP.markedImage τ).val.group = (BorderedWP.markedImage ρ).val.group ∧
      (∀ a, τ.val.hom a = ρ.val.hom (d a)) ∧
      ∀ i, pslConjugateOrInverse ((P).generator (σ i)) (d ((P).generator i))

/-- The transposition case uses the actual measured cusp slide. -/
theorem labelled_slice_swap (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (i j : Fin n) (hij : i ≠ j) : labelledSliceRelabelling W J st L hL (Equiv.swap i j) := by
  let l := classicalLift (Deck (R).val) (R).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck (R).val) (R).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R).val) (R).val.property.2
  obtain ⟨r,hr⟩ := original_marked_boundary_swap_of_measured_cusp_slides_with_frames W J st l
    (original_native_measured_cusp_slide_with_frames W J st l) L hL i j hij
  let a := (B).toOriginal L hL
  let b := (B).toOriginal (L ∘ Equiv.swap i j) (fun k => hL (Equiv.swap i j k))
  let m := (r.moduliHomeomorph P L).toMeasurableEquiv
  refine ⟨(a.symm.trans m).trans b,?_,?_⟩
  · exact ((B).measure_preserving _ _).comp
      ((moduli_measurePreserving_of_marked (B).family r L hL hr).comp
        (((B).measure_preserving L hL).symm a))
  · intro ρ
    refine ⟨r.move P L ρ,r.deck,?_,r.move_image_group P L ρ,fun _ => rfl,r.peripheral⟩
    change b (m (a.symm (a (BorderedWP.toModuli ρ)))) = _
    rw [a.symm_apply_apply]
    rfl

/-- Iterate on the actual marked representatives, without permuting equal-length ends. -/
theorem labelled_slice_relabelling (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (σ : Equiv.Perm (Fin n)) : labelledSliceRelabelling W J st L hL σ := by
  classical
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    refine ⟨MeasurableEquiv.refl _,⟨measurable_id,Measure.map_id⟩,fun ρ =>
      ⟨ρ,1,rfl,rfl,fun _ => rfl,fun _ => ?_⟩⟩
    exact pslConjugateOrInverse_equivalence.refl _
  | mul_swap f i j hne ih =>
    let k := Equiv.swap i j
    obtain ⟨a,ha,pa⟩ := ih
    obtain ⟨b,hb,pb⟩ := labelled_slice_swap W J st (L ∘ f) (fun u => hL (f u)) i j hne
    refine ⟨a.trans b,hb.comp ha,fun ρ => ?_⟩
    obtain ⟨τ,d,ht,he,hd,hp⟩ := pa ρ
    obtain ⟨υ,c,hu,hg,hc',hq⟩ := pb τ
    exact ⟨υ,d*c,(congrArg b ht).trans hu,hg.trans he,
      fun v => (hc' v).trans (hd (c v)),fun v =>
        pslConjugateOrInverse_equivalence.trans (hp (k v)) (pslConjugateOrInverse_map d (hq v))⟩

end WP.V5.Stage1.LiteralCutTransplant

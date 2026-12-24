import Papers.WP.Proof.Tight.JointCuspShortest

/-! Retain the marked change of deck generators in the measure-preserving
permutation of boundary lengths on each child of the original cut. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspRelabel
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {f u : Equiv.Perm (Fin n)}

def identity (P : PeripheralSystem R.val n) : PeripheralRelabelling P 1 where
  deck := 1
  peripheral _ := pslConjugateOrInverse_equivalence.refl _
  lift := Homeomorph.refl ℍ
  lift_isotopy := ⟨fun _ => Homeomorph.refl ℍ, rfl, rfl, continuous_snd, continuous_snd⟩
  lift_equivariant _ _ := rfl

def compose (a : PeripheralRelabelling P f) (b : PeripheralRelabelling P u) :
    PeripheralRelabelling P (f * u) where
  deck := a.deck * b.deck
  peripheral i := pslConjugateOrInverse_equivalence.trans (a.peripheral (u i))
    (pslConjugateOrInverse_map a.deck (b.peripheral i))
  lift := b.lift.trans a.lift
  lift_isotopy := by
    obtain ⟨F, hF₀, hF₁, hF, hFi⟩ := b.lift_isotopy
    obtain ⟨G, hG₀, hG₁, hG, hGi⟩ := a.lift_isotopy
    refine ⟨fun t => (F t).trans (G t), ?_, ?_, hG.comp (continuous_fst.prodMk hF),
      hFi.comp (continuous_fst.prodMk hGi)⟩
    · change (F ⟨0, by norm_num⟩).trans (G ⟨0, by norm_num⟩) = Homeomorph.refl ℍ
      rw [hF₀, hG₀]
      rfl
    · change (F ⟨1, by norm_num⟩).trans (G ⟨1, by norm_num⟩) = b.lift.trans a.lift
      rw [hF₁, hG₁]
  lift_equivariant d z := by
    change a.lift (b.lift _) = _
    rw [b.lift_equivariant, a.lift_equivariant]
    rfl

lemma marked_id (P : PeripheralSystem R.val n) (A : Fin n → ℝ) :
    ⇑((identity P).markedHomeomorph P A) = id := by
  funext x
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  rfl

lemma marked_comp (a : PeripheralRelabelling P f) (b : PeripheralRelabelling P u)
    (A : Fin n → ℝ) :
    ⇑((compose a b).markedHomeomorph P A) =
      b.markedHomeomorph P (A ∘ f) ∘ a.markedHomeomorph P A := by
  funext x
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  rfl

variable (hs : Stable g n) (Slices : ClassicalBorderedSlices W₀)
  (A : Fin n → ℝ) (hA : ∀ j, 0 ≤ A j)

local notation "S₀" => (W₀).typeData g n hs
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g n hs

set_option maxHeartbeats 1400000 in
-- Compose the marked measures through all transpositions on the native slice.
lemma marked (f : Equiv.Perm (Fin n)) :
    ∃ a : PeripheralRelabelling (P₀) f,
      MeasurePreserving (a.markedHomeomorph (P₀) A)
        (markedFNMeasure ((N₀).family.coordinates A hA))
        (markedFNMeasure ((N₀).family.coordinates (A ∘ f) (fun i => hA (f i)))) := by
  classical
  induction f using Equiv.Perm.swap_induction_on' with
  | one =>
    refine ⟨identity (P₀), ?_⟩
    rw [marked_id]
    exact MeasurePreserving.id _
  | mul_swap f i j hij ih =>
    obtain ⟨a, ha⟩ := ih
    let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
    let _ : DiscreteTopology l.group :=
      classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
    let _ : IsCancelSMul l.group ℍ :=
      classicalLift_free (Deck (R₀).val) (R₀).val.property.2
    obtain ⟨b, hb⟩ := original_marked_boundary_swap_of_measured_cusp_slides_with_frames
      W₀ Slices hs l (original_native_measured_cusp_slide_with_frames W₀ Slices hs l)
      (A ∘ f) (fun i => hA (f i)) i j hij
    refine ⟨compose a b, ?_⟩
    rw [marked_comp]
    exact hb.comp ha

set_option maxHeartbeats 1200000 in
-- Descend the marked equivalence through both actual WP quotient realizations.
theorem permute (f : Equiv.Perm (Fin n)) :
    ∃ (e : actualWPModuli g n A ≃ᵐ actualWPModuli g n (A ∘ f))
      (a : PeripheralRelabelling (P₀) f),
      MeasurePreserving e (actualWPModuliMeasure g n A) (actualWPModuliMeasure g n (A ∘ f)) ∧
      ∀ ρ : MarkedRepresentation (P₀) A,
        e ((N₀).toOriginal A hA (toModuli ρ)) =
          (N₀).toOriginal (A ∘ f) (fun i => hA (f i)) (toModuli (a.move (P₀) A ρ)) := by
  obtain ⟨a, ha⟩ := marked hs Slices A hA f
  let l := (N₀).toOriginal A hA
  let t := (N₀).toOriginal (A ∘ f) (fun i => hA (f i))
  let m := (a.moduliHomeomorph (P₀) A).toMeasurableEquiv
  refine ⟨(l.symm.trans m).trans t, a, ?_, ?_⟩
  · exact ((N₀).measure_preserving _ _).comp
      ((moduli_measurePreserving_of_marked (N₀).family a A hA ha).comp
        (((N₀).measure_preserving A hA).symm l))
  · intro ρ
    change t (m (l.symm (l _))) = _
    rw [l.symm_apply_apply]
    rfl

end WP.V5.GenuineChildCut.CuspRelabel
end

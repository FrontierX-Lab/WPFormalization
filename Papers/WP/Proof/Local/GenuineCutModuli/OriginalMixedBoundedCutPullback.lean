import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMixedCoreMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberReferenceFineCut

/-! A genuine interior coarse-chamber cut reads back in its same mixed
original marking, with its assigned physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking WP.V5.Local.CutTree WP.V5.GenuineChildCut

set_option maxHeartbeats 1000000 in
-- The actual core marking retains the exact length and the original source group.
/-- The actual mixed marking pulls back an original interior cut and
all its periods using only the native peripheral representation. -/
theorem original_mixed_bounded_cut_pulls_back_of_peripheral
    {R : CofiniteSurfaceGroup} {a k : ℕ} (P : PeripheralSystem R.val (a + k))
    (L : PositiveLengths k)
    (ρ : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L.val))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) {r : ℕ}
    (b : Fin r → PSLAxis (BorderedWP.markedImage ρ)) (hb : IsSimpleCut (BorderedWP.markedImage ρ) b)
    (hInside : ∀ i, range (b i).axis ⊆
      interior (CoreCover.coreDomain (Deck (BorderedWP.markedImage ρ)))) :
    ∃ c : Fin r → PSLAxis R.val, IsSimpleCut R.val c ∧
      ∀ i, physicalLength (ρ.val.hom (c i).deck) = (b i).period := by
  obtain ⟨B,M,hM,_⟩ := original_mixed_representation_has_literal_core_marking_of_peripheral P L ρ l
  obtain ⟨c,hc,hWord⟩ := original_chamber_core_marking_pulls_back_simple_cut M b hb
    (fun i => original_core_interior_axis_is_nonperipheral B (b i) (hInside i))
  refine ⟨c,hc,fun i => ?_⟩
  have hEqui : ρ.val.hom (c i).deck = ((b i).deck : PSL2) := by
    rw [← hM,CoreMarking.representation_apply,hWord,M.equivalence.apply_symm_apply]
  rw [hEqui]
  exact (psl_period_eq_translationLength _ (b i).axis (b i).isometry (b i).period
    (b i).period_pos (b i).translates).symm

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {g a k : ℕ} {st : WP.Stable g (a + k)} (S : ClassicalWPTypeSource SB g (a + k) st)
  (L : PositiveLengths k)
  (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral
    (Fin.append (fun _ : Fin a => 0) L.val))

set_option maxHeartbeats 1000000 in
-- The chart pullback retains the exact marked equivalence and actual physical length.
/-- The genuine original mixed marking pulls back every interior
simple geodesic in the same chamber with no change to its physical period. -/
theorem original_mixed_bounded_cut_pulls_back
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) {r : ℕ}
    (b : Fin r → PSLAxis (BorderedWP.markedImage ρ)) (hb : IsSimpleCut (BorderedWP.markedImage ρ) b)
    (hInside : ∀ i, range (b i).axis ⊆
      interior (CoreCover.coreDomain (Deck (BorderedWP.markedImage ρ)))) :
    ∃ c : Fin r → PSLAxis S.reference.val, IsSimpleCut S.reference.val c ∧
      ∀ i, physicalLength (ρ.val.hom (c i).deck) = (b i).period :=
  original_mixed_bounded_cut_pulls_back_of_peripheral S.referencePeripheral L ρ l b hb hInside

end WP.V5.BoundaryRelabelProposal

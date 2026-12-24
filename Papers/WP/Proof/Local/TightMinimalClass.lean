import Papers.WP.Proof.Local.TightShortSimple
import Papers.WP.Proof.Tight.JointTightPointLaw

/-! Minimality on the filled surface for the actual marked WP catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMinimum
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
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open WP.V5.Local.WordMinimum
open Protected WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

open TightWords CuspShore PrunedWeights CuspAxisTest

theorem marked_simple (q : MarkedClass P L) (hL : L = fun _ => 0)
    {w : ReferenceUnorientedWord R} (h : Least q w) : Simple P w := by
  subst L
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep q
  have he : toMarkedClass ρ = q := hρ
  rw [← he] at h
  let τ : FN.MarkedRepresentation P :=
    ⟨ρ.val, ((actualZeroSliceIdentification P).admissible_iff ρ.val).mp ρ.property⟩
  let Λ := FN.markedImage τ
  let l := surfaceLift Λ
  let _ : IsCancelSMul (Deck Λ) ℍ := native_free_of_torsionFree (Deck Λ) Λ.property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Λ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Λ) l
  obtain ⟨F, _, hAct⟩ := τ.property.marking
  exact least_simple (toMarkedClass ρ) Λ l (markedImageDeckEquiv τ) (TightWords.physical ρ)
    F hAct (actual_marked_image_axial_iff τ)
    (TightPointLaw.positive _ rfl) h

theorem minimum_of_least (q : MarkedClass P L) (hL : L = fun _ => 0)
    (ties : ∀ u v, Simple P u → Simple P v → Survives P u → Survives P v →
      TightWords.length q u = TightWords.length q v → u = v)
    {w : ReferenceUnorientedWord R} (h : Least q w) : TightPointLaw.Minimum q w := by
  refine ⟨h.1, fun v hv hle => ?_⟩
  have hs : Survives P v := fun e => h.1 (hv.symm.trans e)
  have hm : Least q v := ⟨hs,fun u hu => hle.trans (h.2 u hu)⟩
  exact ties v w (marked_simple q hL hm) (marked_simple q hL h)
    hs h.1 (le_antisymm hle (h.2 v hs))

end WP.V5.GenuineChildCut.TightMinimum

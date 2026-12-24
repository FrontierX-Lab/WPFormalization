import Papers.WP.Proof.Tight.JointTightGeometry
import Papers.WP.Proof.Local.BallBorel.DisplacementRoots

/-! A minimum among all classes nontrivial after filling the cusps.
Taking the primitive root cannot increase the physical length. -/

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

def Survives (P : PeripheralSystem R.val n) (w : ReferenceUnorientedWord R) : Prop :=
  CuspDefect.projection P 0 w ≠ word P 0 1

theorem survives_deck (a : Deck R.val) :
    Survives P (referenceUnorientedWord a) ↔
      a ∉ Subgroup.normalClosure (CuspDefect.freeSet P 0) :=
  not_congr (word_one P 0 a)

theorem survives_mul (a b : Deck R.val) (h : Survives P (referenceUnorientedWord (a * b))) :
    Survives P (referenceUnorientedWord a) ∨ Survives P (referenceUnorientedWord b) := by
  simp only [survives_deck] at h ⊢
  exact or_iff_not_imp_left.mpr fun ha hb => h (Subgroup.mul_mem _ (not_not.mp ha) hb)

theorem physical_lower (a : PSL2) (z : ℍ) :
    physicalLength a ≤ dist z (a • z) :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩ ⟨z, rfl⟩

theorem power_shorter (q : MarkedClass P L) (a : Deck R.val) (m : ℕ) (hm : 0 < m) :
    TightWords.length q (referenceUnorientedWord a) ≤
      TightWords.length q (referenceUnorientedWord (a ^ m)) := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep q
  have he : toMarkedClass ρ = q := hρ
  rw [← he]
  rw [TightWords.physical, TightWords.physical, map_pow]
  let Λ := BorderedWP.markedImage ρ
  apply le_csInf (range_nonempty _)
  rintro _ ⟨z,rfl⟩
  exact (physical_lower _ z).trans (BallBorel.point_displacement_le_positive_power
    (Deck Λ) Λ.property.2 _ (TightWords.deckEquiv ρ a).property m hm z)

theorem short_primitive (q : MarkedClass P L) {w : ReferenceUnorientedWord R}
    (hw : Survives P w) :
    ∃ u : ReferenceUnorientedWord R, Primitive u ∧ Survives P u ∧
      TightWords.length q u ≤ TightWords.length q w := by
  obtain ⟨b, hb⟩ := Quot.exists_rep w
  have h : referenceUnorientedWord b = w := hb
  rw [← h] at hw ⊢
  rw [survives_deck] at hw
  have hn : (b : PSL2) ≠ 1 := fun e => hw (by
    rw [show b = 1 from Subtype.ext e]
    exact Subgroup.one_mem _)
  obtain ⟨a,ha,m,hm,he,_⟩ := BallBorel.exists_primitive_power_with_displacement
    (Deck R.val) R.val.property.2 b b.property hn
  let c : Deck R.val := ⟨a, ha.1⟩
  have hc : c ^ m = b := Subtype.ext he
  have hp : IsPrimitiveDeck R.val c :=
    ⟨fun e => ha.2.1 (congrArg Subtype.val e), fun d k hk e =>
      ha.2.2 d d.property k hk (congrArg Subtype.val e)⟩
  refine ⟨_, ⟨c, rfl, hp⟩, (survives_deck _).mpr (fun t => hw ?_), ?_⟩
  · rw [← hc]
    exact Subgroup.pow_mem _ t m
  · rw [← hc]
    exact power_shorter q c m hm

end WP.V5.GenuineChildCut.TightMinimum

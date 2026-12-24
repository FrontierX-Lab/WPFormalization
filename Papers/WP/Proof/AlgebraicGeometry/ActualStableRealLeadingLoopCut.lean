import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLoopReference

/-! One or two simple waist walks produce an actual ordered simple neck cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Walk

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Local.WordMinimum
open scoped unitInterval


variable {S : Fixed} {r : ℕ} {w : S.Words}
local notation "Γ" => S.Source.val
variable (ρ : S.Reps) (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
local notation "Y" => BorderedWP.markedImage ρ
local notation "m" => markedReferenceDeckEquiv ρ
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l

open WP.Geometry.HyperbolicGaps.Normal
variable (h : ∀ i, 0 < S.L i) {a b : Deck S.Source.val}

include h in
theorem one (hw : BasedPair.label a b = w)
    (u : Loop l.group (δ (b * a))) (hb : InteriorWord S (b * a)) :
    Nonempty (NeckCut S 1 w) := by
  have hempty (i j : Fin 1) (e : i ≠ j) : False := e (Subsingleton.elim i j)
  obtain ⟨A,hA,he⟩ := pull ρ l h (fun _ : Fin 1 => b * a) (fun _ => u) (fun _ => hb)
    (fun i j e => (hempty i j e).elim) (fun i j e => (hempty i j e).elim)
  refine ⟨a,b,hw,A,hA,fun i => ?_⟩
  rw [he,ite_eq_right (by omega)]
  exact pslConjugateOrInverse_equivalence.refl _

include h in
theorem two (hw : BasedPair.label a b = w)
    (u : Loop l.group (δ b)) (v : Loop l.group (δ (b * a)))
    (hb : InteriorWord S b) (hc : InteriorWord S (b * a)) (hd : Disjoint u.trace v.trace)
    (hne : ¬ pslConjugateOrInverse b (b * a)) : Nonempty (NeckCut S 2 w) := by
  let f (i : Fin 2) := if i = 0 then b else b * a
  let T (i : Fin 2) : Loop l.group (δ (f i)) := by
    unfold f
    split
    · exact u
    exact v
  have hI (i) : InteriorWord S (f i) := by unfold f; split <;> assumption
  have hD (i j : Fin 2) (e : i ≠ j) : Disjoint (T i).trace (T j).trace := by
    fin_cases i <;> fin_cases j
    · exact (e rfl).elim
    · exact hd
    · exact hd.symm
    exact (e rfl).elim
  have hN (i j : Fin 2) (e : i ≠ j) : ¬ pslConjugateOrInverse (f i) (f j) := by
    fin_cases i <;> fin_cases j
    · exact (e rfl).elim
    · exact hne
    · exact fun h' => hne (pslConjugateOrInverse_equivalence.symm h')
    exact (e rfl).elim
  obtain ⟨A,hA,he⟩ := pull ρ l h f T hI hD hN
  refine ⟨a,b,hw,A,hA,fun i => ?_⟩
  rw [he]
  fin_cases i <;> exact pslConjugateOrInverse_equivalence.refl _

end Trinion.Walk
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

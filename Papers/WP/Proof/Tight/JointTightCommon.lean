import Papers.WP.Proof.Tight.JointTightExtraAssemble
import Papers.WP.Proof.Tight.JointTightReadback
import Papers.WP.Proof.Local.TightParitySeparation

/-! Assemble the physical seam list and the new simple candidates.
The three capped labels force separation via the order-two character. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssemble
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum WP.V5.Local.CoreCover
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open TightFill
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

open TightGeometry TightExtension

variable {g n r s k : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "G₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "R₀" => actualWPReference g (0 + n) (wpSlice_admissible X).1
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X
variable (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X))
    (Γ : Fin r → geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X)
    (hΓ : geodesics.GoodTuple Γ) (L : ℝ) (hL : ∀ i, geodesics.length (Γ i) ≤ L)
    (ρ : BorderedWP.MarkedRepresentation
      (actualWPPeripheral g (0 + n) (wpSlice_admissible X).1)
      (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
local notation "Ω" => BorderedWP.markedImage ρ
local notation "J" => TightWords.deckEquiv ρ
local notation "Z₀" => fun x : Deck (R₀).val =>
  cappedWord (p := 0) (k := n) (P₀) (referenceUnorientedWord x)
local notation "Y₀" => fun d : Deck (Ω) => (Z₀) ((J).symm d)

set_option maxHeartbeats 1600000 in
-- Align the actual marked representation with the class read from each physical seam.
include hg ht hΓ hL in
theorem common (hρ : toMarkedClass ρ = (q₀)) (A : Fin s → PSLAxis (Ω))
    (hA : IsSimpleCut (Ω) A) (hLA : ∀ i, (A i).period ≤ L)
    (hKeep : ∀ i, ∃ j, (Y₀) (A j).deck = geodesics.cap (Γ i))
    (hTotal : s ≤ r + 1) (hInject : Injective (fun i => (Y₀) (A i).deck))
    (hN : ∀ i, (A i).deck ∉ TightTrace.kernel ρ)
    (β : Fin k → G₀) (hs : ∀ i, geodesics.simple (β i))
    (hp : ∀ i, geodesics.IsProper (β i)) (hb : ∀ i, geodesics.length (β i) ≤ L)
    (hpair : ∀ i j, geodesics.cap (β i) ≠ geodesics.cap (β j) →
      geodesics.disjoint (β i) (β j))
    (hcross : ∀ i j (γ : G₀), γ.val = referenceUnorientedWord ((J).symm (A j).deck) →
      geodesics.cap (β i) ≠ geodesics.cap γ → geodesics.disjoint (β i) γ)
    (x y : Deck (R₀).val)
    (hx : (∃ i, (Z₀) x = (Y₀) (A i).deck) ∨ ∃ i, (Z₀) x = geodesics.cap (β i))
    (hy : (∃ i, (Z₀) y = (Y₀) (A i).deck) ∨ ∃ i, (Z₀) y = geodesics.cap (β i))
    (hxy : (∃ i, (Z₀) (x * y) = (Y₀) (A i).deck) ∨
      ∃ i, (Z₀) (x * y) = geodesics.cap (β i)) :
    ∃ m ≤ k + 1, Extras X Γ m L := by
  let u : Fin s → ActualSimpleOriginalCurve (Ω) := fun i => ⟨A i,hA.1 i⟩
  choose B hB hP hE hLen using fun i => TightReadback.of_curve X ρ hρ (u i) (hN i)
  have hc (i) : geodesics.cap (B i) = (Y₀) (A i).deck :=
    congrArg (cappedWord (p := 0) (k := n) (P₀)) (hE i)
  have hI : Injective (fun i => geodesics.cap (B i)) := by
    intro i j hij
    exact hInject ((hc i).symm.trans (hij.trans (hc j)))
  have hJ (i j) (h : geodesics.cap (B i) ≠ geodesics.cap (B j)) :
      geodesics.disjoint (B i) (B j) :=
    TightReadback.disjoint X ρ (u i) (u j) (B i) (B j) (hE i) (hE j)
      (hA.2 i j (fun e => h (congrArg (fun t => geodesics.cap (B t)) e)))
  have hK (i) : ∃ j, geodesics.cap (B j) = geodesics.cap (Γ i) := by
    obtain ⟨j,hj⟩ := hKeep i
    exact ⟨j,(hc j).trans hj⟩
  obtain ⟨m,hm,Δ,hΔ,he,hl,hβ,hU⟩ := extra X hg ht Γ hΓ L hL B
    (fun i => ⟨hB i,hP i⟩) (fun i => (hLen i).trans_le (hLA i)) hK hTotal hI hJ β
    hs hp hb hpair (fun i j => hcross i j _ (hE j))
  have seen (d : Deck (R₀).val)
      (h : (∃ i, (Z₀) d = (Y₀) (A i).deck) ∨ ∃ i, (Z₀) d = geodesics.cap (β i)) :
      TightParity.Seen Δ d := by
    obtain ⟨i,e⟩|⟨i,e⟩ := h
    · obtain ⟨j,hj⟩ := hU i
      exact ⟨j,e.trans (hj.trans (hc i)).symm⟩
    obtain ⟨j,hj⟩ := hβ i
    exact ⟨j,e.trans hj.symm⟩
  have st : Stable g 0 := by unfold Stable; omega
  exact ⟨m,hm,Δ,hΔ,TightParity.separating Δ hΔ st (seen x hx) (seen y hy)
    (seen (x * y) hxy),he,hl⟩

end WP.V5.GenuineChildCut.TightAssemble
end

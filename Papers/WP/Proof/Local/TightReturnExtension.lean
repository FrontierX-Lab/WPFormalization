import Papers.WP.Proof.Local.TightReturnCandidate
import Papers.WP.Proof.Tight.JointTightCommon
import Papers.WP.Proof.Tight.JointTightClosest

/-! Both types of embedded arc extend a marked prefix by at most three curves. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightReturn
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

open TightGeometry
open TightMarkedCaps

open TightBridgeExtra
variable {g n k r : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "G₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "R₀" => actualWPReference g (0 + n) (wpSlice_admissible X).1
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X

variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (0 + n) (wpSlice_admissible X).1)
    (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
local notation "Ω" => BorderedWP.markedImage ρ
local notation "J" => TightWords.deckEquiv ρ
local notation "Z₀" => fun x : Deck (R₀).val =>
  cappedWord (p := 0) (k := n) (P₀) (referenceUnorientedWord x)
local notation "Y₀" => fun d : Deck (Ω) => (Z₀) ((J).symm d)
local notation "ker₀" => TightTrace.kernel ρ

open TightExtension

set_option maxHeartbeats 1600000 in
-- Reuse the original prefix even when the intermediate cut contains a replacement.
theorem extend (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X))
    (Γ : Fin r → G₀) (hΓ : geodesics.GoodTuple Γ)
    (B H : ℝ) (hB : 0 ≤ B) (hH : 0 ≤ H) (hL : ∀ i, geodesics.length (Γ i) ≤ B)
    (hρ : toMarkedClass ρ = (q₀)) (A : Fin k → PSLAxis (Ω))
    (hA : IsSimpleCut (Ω) A) (hLA : ∀ i, (A i).period ≤ B)
    (hKeep : ∀ i, ∃ j, (Y₀) (A j).deck = geodesics.cap (Γ i))
    (hTotal : k ≤ r + 1) (hInject : Injective (fun i => (Y₀) (A i).deck))
    (hN : ∀ i, (A i).deck ∉ ker₀) (hArc : TightShortArc.Arc A (ker₀) H) :
    ∃ m ≤ 3, Extras X Γ m (2 * (B + H)) := by
  have hh : B ≤ 2 * (B + H) := by linarith
  let _ : (ker₀).Normal := by
    unfold TightTrace.kernel
    exact Subgroup.Normal.map (by infer_instance) _ (J).surjective
  obtain ⟨E,F,hApart,a,s,hi,hs,hsH,hx,hy,ho,ha',hm,c,hc,hE,hF⟩ :=
    TightClosest.closest A hA (ker₀) hArc
  have hW : 2 * (B+s) ≤ 2 * (B+H) := by linarith
  by_cases hd : ∀ d : Deck (Ω), d • c = c → moveWall (Ω) A d E ≠ F
  · obtain ⟨β,x,y,hβ,hp,hb,hcross,hx',hy',hz⟩ :=
      TightBridgeExtra.candidate X hg ρ hρ A hA B hLA hInject hN c E F hd a s hi hs
        hx hy ho ha' hE hF hApart
    obtain ⟨m,hm,h⟩ := TightAssemble.common X hg ht Γ hΓ (2 * (B+H))
      (fun i => (hL i).trans hh) ρ hρ A hA (fun i => (hLA i).trans hh)
      hKeep hTotal hInject hN (fun _ : Fin 1 => β) (fun _ => hβ) (fun _ => hp)
      (fun _ => hb.trans hW) (fun _ _ hn => (hn rfl).elim) (fun _ => hcross) x y
      (.inl hx') (.inl hy') (.inr ⟨0,hz⟩)
    exact ⟨m,by omega,h⟩
  push Not at hd
  obtain ⟨d,hd,he⟩ := hd
  obtain ⟨β,γ,x,y,hβ,hγ,hdis,hx',hy',hz⟩ :=
    TightReturn.candidate X ρ hρ A hA B hLA c E F d hd he a s hi hc hx hy ho ha' hm hE hApart
  let W : Fin 2 → G₀ := ![β,γ]
  have hw (i : Fin 2) : Compatible X ρ A (2 * (B+s)) (W i) := by
    fin_cases i
    · exact hβ
    exact hγ
  have hw' (i j : Fin 2) (hn : geodesics.cap (W i) ≠ geodesics.cap (W j)) :
      geodesics.disjoint (W i) (W j) := by
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · exact hdis hn
    · exact TightExtension.symmetric X β γ (hdis (Ne.symm hn))
    exact (hn rfl).elim
  exact TightAssemble.common X hg ht Γ hΓ (2 * (B+H))
    (fun i => (hL i).trans hh) ρ hρ A hA (fun i => (hLA i).trans hh)
    hKeep hTotal hInject hN W (fun i => (hw i).1) (fun i => (hw i).2.1)
    (fun i => (hw i).2.2.1.trans hW) hw' (fun i => (hw i).2.2.2) x y
    (.inr ⟨1,hx'⟩) (.inr ⟨0,hy'⟩) (.inl hz)

end WP.V5.GenuineChildCut.TightReturn
end

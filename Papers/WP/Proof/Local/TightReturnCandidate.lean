import Papers.WP.Proof.Local.TightReturnProduct
import Papers.WP.Proof.Tight.JointTightReturnDown
import Papers.WP.Proof.Tight.JointTightBridgeExtra

/-! Two simple candidates on one shore, with their original marked classes. -/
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
variable {g n k : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "G₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "R₀" => actualWPReference g (0 + n) (wpSlice_admissible X).1
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X

variable (hg : 2 ≤ g) (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (0 + n) (wpSlice_admissible X).1)
    (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
local notation "Ω" => BorderedWP.markedImage ρ
local notation "J" => TightWords.deckEquiv ρ
local notation "Z₀" => fun x : Deck (R₀).val =>
  cappedWord (p := 0) (k := n) (P₀) (referenceUnorientedWord x)
local notation "Y₀" => fun d : Deck (Ω) => (Z₀) ((J).symm d)
local notation "ker₀" => TightTrace.kernel ρ

def Compatible (A : Fin k → PSLAxis (Ω)) (B : ℝ) (β : G₀) : Prop :=
  geodesics.simple β ∧ geodesics.IsProper β ∧ geodesics.length β ≤ B ∧
  ∀ i (γ : G₀), γ.val = referenceUnorientedWord ((J).symm (A i).deck) →
    geodesics.cap β ≠ geodesics.cap γ → geodesics.disjoint β γ

theorem compatible (A : Fin k → PSLAxis (Ω)) (ha : IsSimpleCut (Ω) A)
    (B : ℝ) (v : ActualSimpleOriginalCurve (Ω)) (β : G₀)
    (hs : geodesics.simple β) (hp : geodesics.IsProper β)
    (he : β.val = referenceUnorientedWord ((J).symm v.val.deck))
    (hl : geodesics.length β = v.val.period)
    (hm : physicalLength (v.val.deck : PSL2) ≤ B)
    (hh : ∀ i, Disjoint (pslAxisTrace (Ω) v.val) (pslAxisTrace (Ω) (A i)) ∨
      pslConjugateOrInverse v.val.deck (A i).deck) : Compatible X ρ A B β := by
  refine ⟨hs,hp,?_,fun i γ hγ hn =>
    TightReadback.disjoint_or_same X ρ v ⟨A i,ha.1 i⟩ β γ he hγ hn (hh i)⟩
  have h : physicalLength (v.val.deck : PSL2) = v.val.period :=
    pslWaistLength_eq_period _ v.val.axis v.val.isometry _ v.val.period_pos v.val.translates
  rwa [hl,← h]

set_option maxHeartbeats 1000000 in
-- Both words carry the initial wall to the final one, so neither is killed.
theorem candidate (hρ : toMarkedClass ρ = (q₀))
    (A : Fin k → PSLAxis (Ω)) (ha : IsSimpleCut (Ω) A)
    (B : ℝ) (hLength : ∀ i, (A i).period ≤ B)
    (c : Vertex (Ω) A) (E F : LiftedWall (Ω) A)
    (d : Deck (Ω)) (hd : d • c = c) (he : moveWall (Ω) A d E = F)
    (a : ℝ → ℍ) (s : ℝ) (hi : Isometry a) (ht : CuspRun.Through c a 0 s)
    (hx : a 0 ∈ E.val) (hy : a s ∈ F.val)
    (ho : ∀ t ∈ Ioo 0 s, a t ∈ CutTree.cutOpen (Ω) A)
    (ha' : InjOn (Representation.projection (Ω) ∘ a) (Ico 0 s))
    (hm : ∀ x ∈ E.val, ∀ y ∈ F.val, s ≤ dist x y)
    (hE : Adjacent A c E) (hApart : TightShortArc.Apart A (ker₀) E F) :
    ∃ (β γ : G₀) (x y : Deck (R₀).val),
      Compatible X ρ A (2 * (B+s)) β ∧ Compatible X ρ A (2 * (B+s)) γ ∧
      (geodesics.cap β ≠ geodesics.cap γ → geodesics.disjoint β γ) ∧
      (Z₀) x = geodesics.cap γ ∧ (Z₀) y = geodesics.cap β ∧
      ∃ i, (Z₀) (x*y) = (Y₀) (A i).deck := by
  let l := classicalLift (Deck (Ω)) (Ω).property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck (Ω)) (Ω).property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (Ω)) (Ω).property.2
  have hne : E ≠ F := fun h => hApart 1 (Subgroup.one_mem _) ((TightShortArc.move_one A E).trans h)
  obtain ⟨u,i,hu,hL,huv,hu₀⟩ := represented A ha E
  obtain ⟨p,q,hp,hpc,hqc,hq,hb,hb',hw⟩ :=
    pair c l ha E F hne a hi s ht hx hy ho ha' hm hE d hd he ⟨u,hu₀⟩ hu
  have hpm : moveWall (Ω) A p E = E := by
    apply (mem_wallStabilizer_iff_move _ _ _ _).mp
    rw [TightBridgeArc.wall_group A E u hu]
    rcases hp with rfl|rfl
    · exact Subgroup.mem_zpowers _
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have hn : q ∉ ker₀ := fun h => hApart q h hq
  have hn' : (q*p)⁻¹ ∉ ker₀ := by
    intro h
    apply hApart (q*p) ((Subgroup.inv_mem_iff _).mp h)
    rw [TightShortArc.compose,hpm,hq]
  have hc : (q*p)⁻¹ • c = c := inv_smul_eq_iff.mpr (by rw [mul_smul,hpc,hqc])
  obtain ⟨v,w,hv,hw',hd',hv',hw''⟩ := TightReturnDown.descend l A ha c q (q*p)⁻¹ hqc hc
    (axial X ρ q hn) (axial X ρ _ hn') hw
  obtain ⟨β,hβ,hpβ,heβ,hlβ⟩ := TightReadback.of_curve X ρ hρ v (by rwa [hv])
  obtain ⟨γ,hγ,hpγ,heγ,hlγ⟩ := TightReadback.of_curve X ρ hρ w (by rwa [hw'])
  have hle : s + u.period ≤ 2 * (B+s) := by linarith [ht.1,u.period_pos,hLength i]
  refine ⟨β,γ,(J).symm w.val.deck,(J).symm v.val.deck,?_,?_,?_,?_,?_,i,?_⟩
  · exact compatible X ρ A ha _ v β hβ hpβ heβ hlβ (by rw [hv]; exact hb.trans hle)
      (by rwa [hv])
  · exact compatible X ρ A ha _ w γ hγ hpγ heγ hlγ
      (by rw [hw',Subgroup.coe_inv,WP.V5.Local.CoreMarking.physicalLength_inv]; exact hb'.trans hle)
      (by rwa [hw'])
  · intro h
    exact TightReadback.disjoint_or_same X ρ v w β γ heβ heγ h (by rwa [hv,hw'])
  · exact congrArg (cappedWord (p := 0) (k := n) (P₀)) heγ.symm
  · exact congrArg (cappedWord (p := 0) (k := n) (P₀)) heβ.symm
  rw [← map_mul,hw',hv,show (q*p)⁻¹*q = p⁻¹ by group]
  apply TightBridgeExtra.same X ρ
  exact signed _ _ _ (signed _ _ _ huv hp) (Or.inr rfl)

end WP.V5.GenuineChildCut.TightReturn
end

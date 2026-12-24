import Papers.WP.Proof.Tight.JointTightSurgery
import Papers.WP.Proof.Tight.JointTightBudget
import Papers.WP.Proof.Tight.JointTightMarkedExtra
import Papers.WP.Proof.Tight.JointTightReadback

/-! One surgery rule handles a simple crossing and a nonsimple strict
minimum. The original marked tuple survives as the same ordered prefix. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightSurgeryClose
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

open TightGeometry TightExtension

variable {g n : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "G₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "C" => cappedWord (p := 0) (k := n) (P₀)
local notation "Y" ρ:max => fun d : Deck (BorderedWP.markedImage ρ) =>
  (C) (referenceUnorientedWord ((TightWords.deckEquiv ρ).symm d))

theorem arc (h : TightSurgery.Ready X) : TightExtension.Arc X := by
  intro r hg ht b Γ hΓ hbound γ hp hu hs ho hx
  obtain ⟨ρ,hρ,A,hA,hw,hL,hArc⟩ :=
    TightMarkedArc.arc X hg ht b Γ hΓ hbound γ hp hu hs ho hx
  have hB : 0 ≤ b := (geodesics.length_pos (Γ hx.choose)).le.trans (hbound _)
  have hc (i) : (Y ρ) (A i).deck = geodesics.cap (Γ i) := congrArg (C) (hw i)
  refine h hg ht Γ hΓ b _ hB (geodesics.length_pos γ).le hbound ρ hρ A hA hL
    (fun i => ⟨i,hc i⟩) (Nat.le_succ _) ?_ ?_ hArc
  · intro i j hj
    apply TightMarkedExtra.unique X Γ hΓ
    exact (CuspDefect.projection_eq_capped (P₀) (Γ i).val (Γ j).val).mpr
      ((hc i).symm.trans (hj.trans (hc j)))
  intro i hi
  apply ((TightPointLaw.tight_iff X _).mp (hΓ.2.1 i).2.1).1
  rw [← hw]
  exact (TightReadback.kernel_iff ρ _).mp hi

theorem self (h : TightSurgery.Ready X) : TightBudget.Self X := by
  intro r hg ht δ hδ hshort b Γ hΓ hbound γ hp hu hl hn
  obtain ⟨ρ,hρ,k,hk,A,hA,hL,hN,hI,hKeep,hArc⟩ :=
    TightMarkedExtra.extra X hg ht δ hδ hshort b Γ hΓ hbound γ hp hu hl hn
  have hB : 0 ≤ b := (geodesics.length_pos γ).le.trans hl
  have hkeep (i) : ∃ j, (Y ρ) (A j).deck = geodesics.cap (Γ i) := by
    obtain ⟨j,hj⟩ := hKeep i
    exact ⟨j,(CuspDefect.projection_eq_capped (P₀) _ (Γ i).val).mp hj⟩
  have hi : Injective (fun i => (Y ρ) (A i).deck) := by
    intro i j he
    apply hI
    exact (CuspDefect.projection_eq_capped (P₀) _ _).mpr he
  obtain ⟨m,hm,hm'⟩ := h hg ht Γ hΓ b (b + 4 / δ) hB (by positivity) hbound
    ρ hρ A hA hL hkeep hk hi (fun i h => hN i ((TightReadback.kernel_iff ρ _).mp h)) hArc
  exact ⟨m,by omega,hm'⟩

end WP.V5.GenuineChildCut.TightSurgeryClose
end

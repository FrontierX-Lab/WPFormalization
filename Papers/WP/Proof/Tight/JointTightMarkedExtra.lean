import Papers.WP.Proof.Tight.JointTightAddedArc
import Papers.WP.Proof.Local.TightShortGeodesic

/-! On the actual marked punctured surface a self-intersecting tight
geodesic supplies an embedded connecting arc of uniformly controlled length. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMarkedExtra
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
open TightTrace TightGeometry TightMarkedArc TightMinimum

variable {g n r : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "C₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "P₀" => actualWPPeripheral g (0+n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0+n) (L₀) X
local notation "e₀" => TightWords.deckEquiv

lemma lower (ht : geodesics.NoSimpleLengthTies (X := X)) (δ : ℝ)
    (hshort : ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      δ < geodesics.length γ)
    (ρ : BorderedWP.MarkedRepresentation (P₀) (L₀)) (he : toMarkedClass ρ = (q₀))
    (b : PSLAxis (BorderedWP.markedImage ρ))
    (hb : word (P₀) 0 ((e₀ ρ).symm b.deck) ≠ word (P₀) 0 1) : δ ≤ b.period := by
  have hpos := TightPointLaw.positive (q₀) (append_zero_lengths 0 n)
  have hs : Survives (P₀) (referenceUnorientedWord ((e₀ ρ).symm b.deck)) := hb
  obtain ⟨v,hv,h⟩ := exists_least (q₀) hpos hs
  let c : C₀ := ⟨v,hpos v h.1⟩
  rw [← period ρ b,he]
  exact (hshort c hv ((TightPointLaw.tight_iff X c).mpr (minimal_tight X ht h))
    (marked_simple _ (append_zero_lengths 0 n) h)).le.trans (h.2 _ hs)

lemma unique (Γ : Fin r → C₀) (hΓ : geodesics.GoodTuple Γ) :
    Injective (fun i => CuspDefect.projection (P₀) 0 (Γ i).val) := by
  intro i j he
  apply hΓ.1
  apply Subtype.ext
  rcases le_total (geodesics.length (Γ i)) (geodesics.length (Γ j)) with h|h
  · exact ((TightPointLaw.tight_iff X _).mp (hΓ.2.1 j).2.1).2 _ he h
  exact (((TightPointLaw.tight_iff X _).mp (hΓ.2.1 i).2.1).2 _ he.symm h).symm

set_option maxHeartbeats 1400000 in
-- Carry both the actual realization and the original capped words throughout.
theorem extra (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X)) (δ : ℝ)
    (hδ : 0 < δ)
    (hshort : ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      δ < geodesics.length γ)
    (b : ℝ) (Γ : Fin r → C₀) (hΓ : geodesics.GoodTuple Γ)
    (hbound : ∀ i, geodesics.length (Γ i) ≤ b)
    (γ : C₀) (hp : geodesics.primitive γ) (hu : geodesics.IsTight γ)
    (hl : geodesics.length γ ≤ b) (hn : ¬geodesics.simple γ) :
    ∃ ρ : BorderedWP.MarkedRepresentation (P₀) (L₀), toMarkedClass ρ = (q₀) ∧
    ∃ k ≤ r + 1, ∃ A : Fin k → PSLAxis (BorderedWP.markedImage ρ), IsSimpleCut _ A ∧
      (∀ i, (A i).period ≤ b) ∧
      (∀ i, word (P₀) 0 ((e₀ ρ).symm (A i).deck) ≠ word (P₀) 0 1) ∧
      Injective (fun i => word (P₀) 0 ((e₀ ρ).symm (A i).deck)) ∧
      (∀ j, ∃ i, word (P₀) 0 ((e₀ ρ).symm (A i).deck) = CuspDefect.projection (P₀) 0 (Γ j).val) ∧
      TightShortArc.Arc A (kernel ρ) (b + 4 / δ) := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (q₀)
  have he : toMarkedClass ρ = (q₀) := hρ
  obtain ⟨A,hA,hw⟩ := marked X Γ hΓ ρ
  obtain ⟨a,ha,haL⟩ := TightWords.axis ρ γ.val (by rw [he];exact γ.property) hp
  rw [he] at haL
  let T := CuspDefect.projection (P₀) 0
  let e := e₀ ρ
  let tag := fun d => T (referenceUnorientedWord (e.symm d))
  have hz : tag 1 = word (P₀) 0 1 := by unfold tag;rw [map_one];rfl
  have ha' : tag a.deck = T γ.val := congrArg T ha
  have hw' (i) : tag (A i).deck = T (Γ i).val := congrArg T (hw i)
  have h₀ (i) : tag (A i).deck ≠ tag 1 := by
    rw [hw',hz]
    exact ((TightPointLaw.tight_iff X _).mp (hΓ.2.1 i).2.1).1
  have hi : Injective (fun i => tag (A i).deck) := by
    intro i j h
    exact unique X Γ hΓ ((hw' i).symm.trans (h.trans (hw' j)))
  have ho : γ ∉ Set.range Γ := by
    rintro ⟨i,rfl⟩
    exact hn (hΓ.2.1 i).2.2.1
  have hneq (i) : tag (A i).deck ≠ tag a.deck := by
    rw [hw',ha']
    exact distinct X Γ hΓ γ hu ho i
  have hL (i) : (A i).period ≤ b := by
    rw [← period ρ (A i),hw,he]
    exact hbound i
  have hne : ¬TightMarkedCaps.Embedded a := by
    intro h
    apply hn
    change TightWords.Simple (P₀) γ.val
    rw [← ha]
    exact TightMarkedCaps.original_simple ρ a h _ (e.apply_symm_apply _)
  have hs := (TightPointLaw.tight_iff X γ).mp hu
  have hmin (u) (h : tag u = tag a.deck) : a.period ≤ physicalLength (u : PSL2) := by
    have h₁ : TightWords.length (q₀) (referenceUnorientedWord (e.symm u)) =
        physicalLength (u : PSL2) := by
      rw [← he,TightWords.physical]
      change physicalLength (e (e.symm u) : PSL2) = _
      rw [e.apply_symm_apply]
    rw [haL,← h₁]
    by_contra! hc
    exact hc.ne (congrArg (TightWords.length (q₀)) (hs.2 _ (h.trans ha') hc.le))
  have st : Stable g 0 := by unfold Stable; omega
  obtain ⟨N,hr⟩ := exists_cover ρ (actualWPPeripheral g 0 st)
    (actualWPPants g (0+n) (wpSlice_admissible X).1) (actualWPPants g 0 st)
  have hr' (u v) : tag u = tag v ↔ pslConjugateOrInverse (N.deck u) (N.deck v) := by
    have hr₁ := hr (e.symm u) (e.symm v)
    change tag u = tag v ↔
      pslConjugateOrInverse (N.deck (e (e.symm u))) (N.deck (e (e.symm v))) at hr₁
    rw [e.apply_symm_apply,e.apply_symm_apply] at hr₁
    exact hr₁
  obtain ⟨k,hk,B,hB,hL',h₀',hi',hp',hArc⟩ :=
    TightExtra.extra N tag hr' A hA a (short_spectrum ρ) (axes ρ N hr)
      (axial (actualWPPeripheral g 0 st)) (strict ρ N hr a (by rw [ha,he];exact hs)) hmin
      hne h₀ hi hneq hδ hL (haL.trans_le hl) (fun d hd =>
        lower X ht δ hshort ρ he d (fun h => hd (h.trans hz.symm)))
  refine ⟨ρ,he,k,hk,B,hB,hL',fun i h => h₀' i (h.trans hz.symm),hi',?_,?_⟩
  · intro j
    obtain ⟨i,hh⟩ := hp' j
    exact ⟨i,hh.trans (hw' j)⟩
  rw [kernel_eq ρ N hr]
  exact hArc

end WP.V5.GenuineChildCut.TightMarkedExtra
end

import Papers.WP.Proof.Tight.JointTightReadback
import Papers.WP.Proof.Tight.JointTightBridgeProduct
import Papers.WP.Proof.Tight.JointTightWallProduct
import Papers.WP.Proof.Local.SupportConjugation.Axes

/-! One short simple candidate from an arc joining different boundary circles
of a chamber.  The three filled classes are the actual factors and their product. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightBridgeExtra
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

section Walls
variable {Ω : SurfaceGroup} {k : ℕ} (A : Fin k → PSLAxis Ω) (hs : IsSimpleCut Ω A)

include hs in
theorem represented (E : LiftedWall Ω A) :
    ∃ (u : PSLAxis Ω) (i : Fin k), range u.axis = E.val ∧ u.period = (A i).period ∧
      pslConjugateOrInverse u.deck (A i).deck ∧ Embedded u := by
  obtain ⟨i,d,h⟩ := E.property
  let u := SupportConjugation.conjugateAxis Ω d (A i)
  have hu : range u.axis = E.val := by
    change range ((fun z : ℍ => (d : PSL2) • z) ∘ (A i).axis) = _
    rw [range_comp,h]
  refine ⟨u,i,hu,rfl,⟨d⁻¹,Or.inl ?_⟩,?_⟩
  · change (A i).deck = d⁻¹ * (d * (A i).deck * d⁻¹) * (d⁻¹)⁻¹
    group
  intro s hs' t ht he
  obtain ⟨g,hg⟩ := (Representation.projection_eq_iff Ω _ _).mp he
  exact TightBridgeArc.inject A hs E u hu 0 s t hs' ht g (by
    rw [zero_add,zero_add]
    exact hg)

theorem signed (a b e : Deck Ω) (hc : pslConjugateOrInverse a b)
    (he : e = a ∨ e = a⁻¹) : pslConjugateOrInverse e b := by
  rcases he with rfl|rfl
  · exact hc
  obtain ⟨c,hc|hc⟩ := hc
  · exact ⟨c,Or.inr (by rw [inv_inv];exact hc)⟩
  · exact ⟨c,Or.inl hc⟩

def Adjacent (c : Vertex Ω A) (L : LiftedWall Ω A) : Prop :=
  L.val ⊆ frontier (CutTree.componentRegion Ω A c)

end Walls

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

theorem same (a b : Deck (Ω)) (h : pslConjugateOrInverse a b) : (Y₀) a = (Y₀) b :=
  congrArg (cappedWord (p := 0) (k := n) (P₀)) (Quot.sound (pslConjugateOrInverse_map (J).symm h))

theorem outside (a b : Deck (Ω)) (h : pslConjugateOrInverse a b)
    (hb : b ∉ ker₀) : a ∉ ker₀ := by
  intro ha
  apply hb
  rw [TightReadback.kernel_iff] at ha ⊢
  exact ((TightDictionary.cap_iff (P₀) _ _).mp (same X ρ a b h)).symm.trans ha

theorem cancel (a b : Deck (Ω)) (h : a * b ∈ ker₀) : (Y₀) a = (Y₀) b := by
  have hz := (word_one (P₀) 0 _).mp ((TightReadback.kernel_iff ρ _).mp h)
  rw [map_mul] at hz
  apply (TightDictionary.cap_iff (P₀) _ _).mpr
  change word (P₀) 0 ((J).symm a) = word (P₀) 0 ((J).symm b)
  rw [← word_inv (P₀) 0 ((J).symm b)]
  exact Quot.sound (Or.inr (by rw [inv_inv];exact hz))

theorem axial (d : Deck (Ω)) (hd : d ∉ ker₀) : IsAxial (d : PSL2) := by
  have h := TightPointLaw.positive (toMarkedClass ρ) (append_zero_lengths 0 n)
    (referenceUnorientedWord ((J).symm d)) (fun h => hd ((TightReadback.kernel_iff ρ _).mpr h))
  rw [TightWords.physical] at h
  have ha := (TightWords.positive_axial ρ _).mp h
  change IsAxial ((J) ((J).symm d) : PSL2) at ha
  rwa [MulEquiv.apply_symm_apply] at ha

set_option maxHeartbeats 380000 in
-- Transfer the three unoriented capped words through the physical deck equivalence.
include hg in
theorem candidate (hρ : toMarkedClass ρ = (q₀))
    (A : Fin k → PSLAxis (Ω)) (ha : IsSimpleCut (Ω) A)
    (B : ℝ) (hLength : ∀ i, (A i).period ≤ B)
    (hInject : Injective (fun i => (Y₀) (A i).deck))
    (hN : ∀ i, (A i).deck ∉ ker₀)
    (c : Vertex (Ω) A) (E F : LiftedWall (Ω) A)
    (hd : ∀ d : Deck (Ω), d • c = c → moveWall (Ω) A d E ≠ F)
    (a : ℝ → ℍ) (s : ℝ) (hi : Isometry a) (hs : 0 < s)
    (hx : a 0 ∈ E.val) (hy : a s ∈ F.val)
    (ho : ∀ t ∈ Ioo 0 s, a t ∈ CutTree.cutOpen (Ω) A)
    (ha' : InjOn (Representation.projection (Ω) ∘ a) (Ico 0 s))
    (hE : Adjacent A c E)
    (hF : Adjacent A c F)
    (hApart : TightShortArc.Apart A (ker₀) E F) :
    ∃ (β : G₀) (x y : Deck (R₀).val),
      geodesics.simple β ∧ geodesics.IsProper β ∧ geodesics.length β ≤ 2 * (B + s) ∧
      (∀ i (γ : G₀), γ.val = referenceUnorientedWord ((J).symm (A i).deck) →
        geodesics.cap β ≠ geodesics.cap γ → geodesics.disjoint β γ) ∧
      (∃ i, (Z₀) x = (Y₀) (A i).deck) ∧ (∃ i, (Z₀) y = (Y₀) (A i).deck) ∧
      (Z₀) (x * y) = geodesics.cap β := by
  obtain ⟨u,i,hu,hu',hui,hu₀⟩ := represented A ha E
  obtain ⟨v,j,hv,hv',hvj,_⟩ := represented A ha F
  obtain ⟨e,f,he,hf,hb,hprod⟩ :=
    TightBridgeProduct.product A ha c E F hd a s hi hs hx hy ho ha' hE hF u v hu hv
  have hei := same X ρ _ _ (signed _ _ _ hui he)
  have hfj := same X ρ _ _ (signed _ _ _ hvj hf)
  have hn : f * e ∉ ker₀ := by
    intro hn
    have heq : j = i := hInject (hfj.symm.trans ((cancel X ρ f e hn).trans hei))
    subst j
    have huv := pslConjugateOrInverse_equivalence.trans hui
      (pslConjugateOrInverse_equivalence.symm hvj)
    exact TightWallProduct.marked ρ (actualWPPants g (0 + n) (wpSlice_admissible X).1) hg
      A E F hApart u v hu.symm hv.symm huv hu₀ (outside X ρ _ _ hui (hN i)) e f he hf hn
  obtain ⟨w,hw,hdis⟩ := hprod (axial X ρ _ hn)
  obtain ⟨β,hβ,hp,heβ,hl⟩ :=
    TightReadback.of_curve X ρ hρ w (by rw [hw]; exact hn)
  refine ⟨β,(J).symm f,(J).symm e,hβ,hp,?_,?_,⟨j,hfj⟩,⟨i,hei⟩,?_⟩
  · rw [hl]
    have hh : physicalLength (w.val.deck : PSL2) = w.val.period :=
      pslWaistLength_eq_period _ w.val.axis w.val.isometry _ w.val.period_pos w.val.translates
    rw [← hh,hw]
    linarith [hLength i,hLength j]
  · intro l γ hγ hne
    exact TightReadback.disjoint_or_same X ρ w ⟨A l,ha.1 l⟩ β γ heβ hγ hne (hdis l)
  change _ = cappedWord (p := 0) (k := n) (P₀) β.val
  rw [heβ,hw,map_mul]

end WP.V5.GenuineChildCut.TightBridgeExtra
end

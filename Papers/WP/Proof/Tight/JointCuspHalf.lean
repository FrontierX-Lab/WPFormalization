import Papers.WP.Proof.Tight.JointCuspLog
import Papers.WP.Proof.Local.CutNielsen.ComponentArea

/-! The logarithm can be oriented to develop the prescribed side in the upper half-plane. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspHalf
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
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open CuspLog WP.V5.Local.CutNielsen
open scoped ComplexConjugate

variable {Δ : SurfaceGroup} (b : ActualSimpleOriginalCurve Δ)
  (c : Vertex Δ (CuspGuard.singleton b.val)) (F H : C(ℍ, ℂ))

local notation "B" => CuspGuard.singleton b.val
local notation "C₀" => CutTree.componentRegion Δ (B) c
local notation "fix₀" d:max => componentAction Δ (B) d c = c

def Fibres : Prop :=
  ∀ z w, F z = F w ↔ ∃ d : Deck Δ, (d : PSL2) • z = w ∧ fix₀ d

theorem reflection (h : CuspLog.Lift b F H) : CuspLog.Lift b F
    (⟨fun z => conj (H z), Complex.continuous_conj.comp H.continuous⟩ : C(ℍ, ℂ)) := by
  obtain ⟨hA, hP, he, hD, hC⟩ := h
  refine ⟨fun s => ?_, fun z => ?_, fun z w h => ?_, fun d hd => ?_, fun f g hg hh => ?_⟩
  · simp only [ContinuousMap.coe_mk, hA, Complex.conj_ofReal]
  · simp only [ContinuousMap.coe_mk, hP, map_add, Complex.conj_ofReal]
  · exact he _ _ ((starRingEnd ℂ).injective h)
  · obtain ⟨r, hr⟩ := hD d hd
    refine ⟨r, fun z => ?_⟩
    simp only [ContinuousMap.coe_mk, hr, map_add, Complex.conj_ofReal]
  exact congrArg (starRingEnd ℂ) (hC f g hg hh)

lemma displacement (hF : Fibres b c F) (h : CuspLog.Lift b F H)
    (d : Deck Δ) (hd : fix₀ d) :
    ∃ r : ℝ, ∀ z, H ((d : PSL2) • z) = H z + r :=
  h.2.2.2.1 d.val (fun z => ((hF z _).mpr ⟨d, rfl, hd⟩).symm)

lemma off (hF : Fibres b c F) (h : CuspLog.Lift b F H) :
    ∀ z ∈ (C₀), (H z).im ≠ 0 := by
  intro z hz he
  have he' : H z = H (b.val.axis (H z).re) := by
    rw [h.1]
    exact Complex.ext rfl he
  obtain ⟨d, hd, _⟩ := (hF _ _).mp (h.2.2.1 _ _ he')
  apply hz.1
  refine mem_iUnion.mpr ⟨0, b.val.axis (H z).re, mem_range_self _, ?_⟩
  rw [← hd]
  exact projection_smul Δ d z

lemma positive (hF : Fibres b c F) (h : CuspLog.Lift b F H) :
    ∃ K : C(ℍ, ℂ), CuspLog.Lift b F K ∧ ∀ z ∈ (C₀), 0 < (K z).im := by
  by_cases hp : ∀ z ∈ (C₀), 0 < (H z).im
  · exact ⟨H, h, hp⟩
  push Not at hp
  obtain ⟨z, hz, hn⟩ := hp
  have hc : IsPreconnected (C₀) := by
    obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe c
    rw [componentRegion_eq_componentIn Δ (B) c p hp]
    exact isPreconnected_connectedComponentIn
  refine ⟨_, reflection b F H h, fun w hw => ?_⟩
  change 0 < -(H w).im
  apply neg_pos.mpr
  by_contra! ht
  obtain ⟨x, hx, he⟩ := hc.intermediate_value hz hw
    (Complex.continuous_im.comp H.continuous).continuousOn ⟨hn, ht⟩
  exact off b c F H hF h x hx he

theorem orient (hN : Nontrivial (DownstairsVertex Δ (B)))
    (hc : range b.val.axis ⊆ frontier (C₀))
    (hF : Fibres b c F) (h : CuspLog.Lift b F H) :
    ∃ K : C(ℍ, ℂ), CuspLog.Lift b F K ∧ Coordinates b c K := by
  obtain ⟨K, hK, hk⟩ := positive b c F H hF h
  refine ⟨K, hK, hK.1, hk, ?_, hK.2.1, ?_⟩
  · intro z hz
    obtain ⟨_, ⟨w, hw, he⟩⟩ := mem_iUnion.mp
      (component_frontier_subset_ambient_cut Δ (B) c hz)
    obtain ⟨d, hd⟩ := (projection_eq_iff Δ z w).mp he.symm
    have hfix := CuspReturning.returning b hN c d (b.val.axis 0) z (mem_range_self _)
      (hd.symm ▸ hw) (frontier_subset_closure (hc (mem_range_self _))) (frontier_subset_closure hz)
    obtain ⟨r, hr⟩ := displacement b c F K hF hK d hfix
    obtain ⟨s, rfl⟩ := (show w ∈ range b.val.axis from hw)
    have hh := hr z
    rw [show (d : PSL2) • z = _ from hd, hK.1] at hh
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using
      congrArg Complex.im hh.symm
  intro z w he
  obtain ⟨d, hd, hf⟩ := (hF z w).mp (hK.2.2.1 z w he)
  obtain ⟨r, hr⟩ := displacement b c F K hF hK d hf
  have h₀ := hr z
  rw [hd, ← he] at h₀
  have hz : (r : ℂ) = 0 := add_left_cancel (h₀.symm.trans (add_zero _).symm)
  exact ⟨d, hd, hf, fun u => by rw [hr, hz, add_zero]⟩

end WP.V5.GenuineChildCut.CuspHalf
end

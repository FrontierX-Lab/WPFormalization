import Papers.WP.Proof.Tight.JointTightTurn
import Papers.WP.Proof.Tight.JointTightSlide

/-! A shortest marked representative cannot turn back across a tight seam. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightReduce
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
open WP.Geometry.HyperbolicModel.ConvexDomain

open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open CuspSecant CuspPair
open TightTurn TightSlide CuspRun

section Topological
variable {Γ : SurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis Γ) (ha : IsSimpleCut Γ A)
    (a : PSLAxis Γ) (L : LiftedWall Γ A) (c : Vertex Γ A)
local notation "M" d:max => moveWall Γ A d L
local notation "reg" => componentRegion Γ A

include ha in
theorem less (d : Deck Γ) (hd : d • c = c)
    {s t : ℝ} (hs : a.axis s ∈ L.val) (ht : a.axis t ∈ (M d).val)
    (hl : L.val ⊆ frontier ((reg) c)) (hc : Through c a.axis s t)
    (he : t ≤ s + a.period) : t < s + a.period := by
  refine he.lt_of_ne fun h => ?_
  have h' := TightTurn.shift A a hc
  rw [← h] at h'
  have hn := different A a hc h'
  have hx : (a.deck : PSL2) • a.axis s = a.axis t := by rw [a.translates, ← h]
  have hm : d⁻¹ * a.deck ∈ wallStabilizer Γ A L := by
    rw [mem_wallStabilizer_iff_move]
    by_contra he'
    obtain ⟨w, hw, hwt⟩ := ht
    apply Set.disjoint_left.mp (native_lifted_walls_disjoint Γ A ha he') _ hw
    refine ⟨_, hs, ?_⟩
    change ((d : PSL2)⁻¹ * (a.deck : PSL2)) • a.axis s = _
    rw [mul_smul, hx, ← hwt, inv_smul_smul]
  have hh : (d⁻¹ * a.deck) • c = c := wallStabilizer_fixes_chamber Γ A ha L _ hm c hl
  rw [mul_smul, inv_smul_eq_iff, hd] at hh
  exact hn hh.symm

end Topological

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)
local notation "G" => markedImage ρ
variable {m : ℕ} (A : Fin m → PSLAxis (BorderedWP.markedImage ρ))
    (a : ActualSimpleOriginalCurve (BorderedWP.markedImage ρ))
    (S : Set (Deck (BorderedWP.markedImage ρ)))
local notation "N" => Subgroup.normalClosure S

def Shortest : Prop :=
  ∀ d ∈ N, a.val.period ≤ physicalLength ((a.val.deck * d⁻¹ : Deck (G)) : PSL2)

def Lower : Prop :=
  ∀ (i : Fin m) (d g : Deck (G)), d ∈ N →
    ∀ (b : ActualSimpleOriginalCurve (G)), b.val = signedTranslatedPSLAxis (A i) g false →
    ∀ (j : ℤ), ¬ (3 : ℤ) ∣ j →
    (∃ c : Vertex (G) A, closing ρ b d j • c = c) →
    CuspStraight.Embedded ((markedReferenceDeckEquiv ρ).symm (closing ρ b d j)) →
      (j = 1 ∨ j = -1) ∧ b.val.period ≤ physicalLength (closing ρ b d j : PSL2)

lemma strict (h : Shortest ρ a S) (d : Deck (G)) (hd : d ∈ N)
    {s t : ℝ} (hs : s < t) (ht : t < s + a.val.period) :
    dist (a.val.axis s) (a.val.axis t) ≤
      dist (a.val.axis t) ((d : PSL2) • a.val.axis s) := by
  let z := (d : PSL2) • a.val.axis s
  have hb := (h d hd).trans (CuspCorner.upper _ z)
  have he : ((a.val.deck * d⁻¹ : Deck (G)) : PSL2) • z =
      (a.val.deck : PSL2) • a.val.axis s := by
    change ((a.val.deck : PSL2) * (d : PSL2)⁻¹) • (d : PSL2) • a.val.axis s = _
    rw [mul_smul, inv_smul_smul]
  rw [he] at hb
  have hl := hb.trans (dist_triangle _ (a.val.axis t) _)
  rw [dist_comm z, ← complement a s t hs ht, dist_comm (a.val.axis t) (a.val.axis s)] at hl
  exact le_of_add_le_add_right hl

set_option maxHeartbeats 1500000 in
-- Compare both possible arcs on the same marked waist.
theorem impossible (ha : IsSimpleCut (G) A)
    (hmin : Shortest ρ a S) (hlow : Lower ρ A S) (h : Return A a.val S) : False := by
  obtain ⟨c, W, d, s, t, hd, hdc, hne, hw, hs, ht, hc, hle⟩ := h
  have hl := less A ha a.val W c d hdc hs ht hw hc hle
  let M := moveWall (G) A d W
  obtain ⟨i, g, hg⟩ := M.property
  obtain ⟨b, hb⟩ := CuspCarry.translate (⟨A i, ha.1 i⟩ : ActualSimpleOriginalCurve (G)) g
  have hr : M.val = range b.val.axis := by
    rw [hb, signedTranslatedPSLAxis_range]
    exact hg
  have hclear : Clear a b s t := by
    refine ⟨hc.1, hl, fun u hu h => ?_⟩
    have he : pslConjugateOrInverse (A i).deck b.val.deck := ⟨g, Or.inl (by rw [hb]; rfl)⟩
    rw [pslAxisTrace_eq_of_conjugateOrInverse _ _ he] at h
    exact (hc.2.2.2 u hu).1 (mem_iUnion.mpr ⟨i, h⟩)
  have hfix : b.val.deck • c = c := by
    have hh := moveWall_frontier (G) A d W hw
    change componentAction (G) A d c = c at hdc
    rw [hdc] at hh
    rw [hb]
    exact wallStabilizer_fixes_chamber (G) A ha M _
      (primitive_lift_generator_mem_wallStabilizer (G) A M i g hg) c hh
  have h₁ : (d : PSL2) • a.val.axis s ∈ range b.val.axis := hr.subset ⟨_, hs, rfl⟩
  have h₂ : a.val.axis s ∉ range b.val.axis :=
    fun h => Set.disjoint_left.mp (native_lifted_walls_disjoint (G) A ha hne)
      (hr.symm.subset h) hs
  obtain ⟨k, hk, hk', he⟩ := options ρ a b d hclear h₁ (hr.subset ht) h₂
  have htest (j : ℤ) (hj : ¬ (3 : ℤ) ∣ j) (h : Result ρ a b s t d j) :
      (j = 1 ∨ j = -1) ∧ b.val.period ≤ physicalLength (closing ρ b d j : PSL2) := by
    refine hlow i d g hd b hb j hj ⟨c, ?_⟩
      (CuspPair.read ρ _ _ _ _ ?_ h.1)
    · unfold closing
      rw [mul_smul, hdc]
      exact (MulAction.stabilizer (Deck (G)) c).zpow_mem hfix j
    change (closing ρ b d j : PSL2) • _ =
      ((markedReferenceDeckEquiv ρ ((markedReferenceDeckEquiv ρ).symm
        (closing ρ b d j))) : PSL2) • _
    rw [MulEquiv.apply_symm_apply]
  have hcase := TightSlide.adjacent k (by
    rintro j (rfl | hj) hn
    · exact (htest _ hn hk).1
    rw [Set.mem_singleton_iff] at hj
    subst j
    exact (htest _ hn hk').1)
  have h₃ := strict ρ a S hmin d hd hc.1 hl
  rcases hcase with heq | heq
  · have h₄ := (htest _ (by omega : ¬ (3 : ℤ) ∣ k + 1) hk').2.trans_lt hk'.2
    rw [show closing ρ b d k = d by simp [closing, heq]] at he
    linarith
  have h₄ := (htest _ (by omega : ¬ (3 : ℤ) ∣ k) hk).2.trans_lt hk.2
  rw [show closing ρ b d (k + 1) = d by simp [closing, heq]] at he
  linarith

end WP.V5.GenuineChildCut.TightReduce
end

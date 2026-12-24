import Papers.WP.Proof.Tight.JointTightAssignedMatch
import Papers.WP.Proof.Tight.JointTightWall

/-! Positive marked global minima of the retained classes do not cross any seam. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.GenuineChildCut.TightCrossing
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
open TightAssigned TightAssignedMass TightAssignedParent TightAssignedReflect TightWords
open CuspCarry
open TightAssignedMatch TightAssignedLive TightAssignedApart
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {p n k g : ℕ} {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val (p + n)} {L : Fin p → ℝ} {K : Fin n → ℝ}
    (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (E : ReferencePants R P g) (l : Fin k ↪ Fin (pantsDimension g (p + n)))
    {S : Fin D.components → CofiniteSurfaceGroup}
    (Q : ∀ c, PeripheralSystem (S c).val ((TightAssigned.extend D a).boundaryCount c))
    (T : ∀ c, ReferencePants (S c) (Q c) (D.genus c))
    (j : ∀ c, Deck (S c).val →* Deck R.val)
    (hSide : ∀ c, CuspTag.Side P (E.axis ∘ l) (TightAssigned.extend D a) c (Q c) (j c))
    (hReady : Ready (E.axis ∘ l) (TightAssigned.extend D a) S Q j)
    (hst : Stable g p)
    (x : PositiveLengths k) (ρ : MarkedRepresentation P (Fin.append L K))
    (hρ : ∀ i, physicalLength (ρ.val.hom ((E.axis ∘ l) i).deck) = x.val i)
    (τ : ∀ c, MarkedRepresentation (Q c) (inherited D a L K x c))
    (hτ : ∀ c, (τ c).val = restrictMarkedHolonomy (j c) ρ.val)
    (ht : ∀ c, TightCutKernel.test (order D a c) (D.boundaryCount c) (toMarkedClass (τ c)))
    {Δ : SurfaceGroup} (f : Deck R.val →* Deck Δ)
    (hf : ∀ b d, word P p b = word P p d ↔ pslConjugateOrInverse (f b) (f d))

local notation "U" => E.axis ∘ l
local notation "W" z:max => name P (U) z

include hs T hSide hReady hst in
theorem positive (z : Fin p ⊕ Fin k)
    (hp : 0 < TightWords.length (toMarkedClass ρ) (referenceUnorientedWord (W z)))
    (b : Deck R.val) (hb : word P p b = word P p (W z)) : 0 < physicalLength (ρ.val.hom b) := by
  have hn : ρ.val.hom b ≠ 1 := by
    intro he
    have h := ρ.property.faithful (he.trans (map_one ρ.val.hom).symm)
    have hw : word P p (W z) = word P p 1 := hb.symm.trans (by rw [h])
    cases z with
    | inl i => exact TightAssignedInk.survives P E hst i hw
    | inr i => exact alive D a hs (U) Q T j hSide hReady.2 i hw
  by_contra h
  have hpar := (parabolic_iff_not_axial_of_deck (BorderedWP.markedImage ρ) _
    (show ρ.val.hom b ∈ ρ.val.hom.range from ⟨b,rfl⟩) hn).mpr
      (mt (TightWords.positive_axial ρ b).mpr h)
  obtain ⟨r, c, m, hr, _, hm⟩ := (ρ.property.cusps b).mp hpar
  let Z (i : Fin (p + n)) := p ≤ i.val ∨ i = r
  have hZ (i t : Fin p) (hi : Z (i.castAdd n)) (ht : Z (t.castAdd n)) : i = t := by
    have hi' := hi.resolve_left i.isLt.not_ge
    have ht' := ht.resolve_left t.isLt.not_ge
    exact Fin.ext (congrArg (@Fin.val (p + n)) (hi'.trans ht'.symm))
  obtain ⟨F,hF,hG⟩ := tint D a hs (U) Q T j hSide hReady.2 Z (fun _ => Or.inl) hZ
  have h₁ : F b = 1 := by
    rw [hm, map_mul, map_mul, map_inv, map_zpow, (hF r).mpr (Or.inr rfl)]
    simp
  have h₂ := (kernel_iff P _ _ hb F (fun i hi => (hF i).mpr (Or.inl hi))).mp h₁
  cases z with
  | inr i => exact hG i h₂
  | inl i =>
    have he := ((hF (i.castAdd n)).mp h₂).resolve_left i.isLt.not_ge
    change 0 < TightWords.length _ (referenceUnorientedWord (P.generator (i.castAdd n))) at hp
    rw [TightWords.physical, original_mixed_peripheral_physicalLength, he, hr] at hp
    exact lt_irrefl _ hp

include hs T hSide hReady hρ hτ ht hf in
theorem fence : TightWall.Fence p ρ E l := by
  intro i m hm b hE hFix he
  have hq : f ((U) i).deck ≠ 1 := by
    intro h
    apply alive D a hs (U) Q T j hSide hReady.2 i
    apply (hf _ _).mpr
    rw [h, map_one]
    exact pslConjugateOrInverse_equivalence.refl _
  have hn : b ≠ 1 := by
    intro h
    have h₀ := he.symm.trans (congrArg (fun w => word P p w) h)
    have hz := (hf _ _).mp h₀
    rw [map_zpow, map_one] at hz
    have hm' : m ≠ 0 := by omega
    have hInf : ¬IsOfFinOrder (f ((U) i).deck) := by
      intro hfin
      obtain ⟨r, hr, hpow⟩ := hfin.exists_pow_eq_one
      exact hq (Δ.property.2 _ r hr hpow)
    apply hm'
    apply injective_zpow_iff_not_isOfFinOrder.mpr hInf
    change f ((U) i).deck ^ m = f ((U) i).deck ^ (0 : ℤ)
    rw [zpow_zero]
    obtain ⟨d, hd | hd⟩ := pslConjugateOrInverse_equivalence.symm hz
    · simpa using hd
    simpa using hd
  have hh : word P p b = word P p ((U) i).deck ∧
      physicalLength (ρ.val.hom ((U) i).deck) ≤ physicalLength (ρ.val.hom b) := by
    rcases CuspStraight.realize P b hn hE with ⟨r, hr⟩ | ⟨y, rfl⟩
    · have hw : word P p (P.generator r) = word P p b := congrArg (CuspDefect.projection P p) hr
      exact (peripheral D a hs (U) Q T j hSide hReady.2 r i m hm (hw.trans he)).elim
    by_cases hc : ∃ t : Fin k, pslConjugateOrInverse ((U) t).deck y.val.deck
    · obtain ⟨t, hh⟩ := hc
      have hw : word P p ((U) t).deck = word P p y.val.deck := Quot.sound (Or.inl hh)
      have hi := seamIndex D a hs (U) Q T j hSide hReady.2 i t m hm (hw.trans he).symm
      subst t
      have heq : referenceUnorientedWord ((U) i).deck =
          referenceUnorientedWord y.val.deck := Quot.sound hh
      refine ⟨hw.symm, le_of_eq ?_⟩
      rw [← TightWords.physical, ← TightWords.physical, heq]
    have hd (t : Fin k) : Disjoint (pslAxisTrace R.val ((U) t)) (pslAxisTrace R.val y.val) :=
      (TightFixed.disjoint E l y hFix t).resolve_right (not_exists.mp hc t)
    have h₀ := power D a hs (U) Q T j hSide hReady y i m hm hd he
    have h₁ := TightAssignedReflect.strict D a hs (U) Q T j hSide hReady x ρ τ hτ ht
      y (.inr i) hd h₀
    exact ⟨h₀, (hρ i).trans_le h₁.le⟩
  have hz := (hf _ _).mp (he.symm.trans hh.1)
  rw [map_zpow] at hz
  exact ⟨TightSlide.rigid _ hq m hz, hh.2⟩

include hs T hSide hReady hst hρ hτ ht hf in
theorem no_crossing : NoCrossing (toMarkedClass ρ) (U) := by
  intro z y hp hm i hne hd
  have hz : word P p y.val.deck = word P p (W z) := hm.1
  have hfix : ∃ v : Vertex R.val (U), (W z) • v = v := by
    cases z with
    | inl r =>
      exact ⟨_, cuspVertex_fixed R.val (U) P (r.castAdd n)⟩
    | inr r => exact TightFixed.wall_fixed (U) (CuspAdapted.simple E l) r
  apply TightWall.exclude p ρ E l y (fence D a hs E l Q T j hSide hReady x ρ hρ τ hτ ht f hf)
    _ (TightFixed.capped P (U) p _ _ hz hfix) i ⟨hne, hd⟩
  intro b hb
  have he := hb.trans hz
  have h₀ := positive D a hs E l Q T j hSide hReady hst ρ z hp b he
  have h₁ := hm.2.2 (referenceUnorientedWord b) he
  rw [TightWords.physical, TightWords.physical] at h₁
  exact h₁ h₀

end WP.V5.GenuineChildCut.TightCrossing
end

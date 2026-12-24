import Papers.WP.Proof.Tight.JointTightMarkedCaps
import Papers.WP.Proof.Local.TightPowerSegments
import Papers.WP.Proof.Local.TightPowerMarked
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceMixedSlice

/-! Tight equality for mixed markings. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMarkedCaps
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


variable {R S : CofiniteSurfaceGroup} {p n : ℕ}
    {P : PeripheralSystem R.val (p + n)} {Q : PeripheralSystem S.val p}
    {L : Fin p → ℝ} {K : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P (Fin.append L K))
    (σ : BorderedWP.MarkedRepresentation Q L)
    (M : Cover R.val S.val)
    (hQ : ∀ i : Fin p, referenceUnorientedWord (M.deck (P.generator (i.castAdd n))) =
      referenceUnorientedWord (Q.generator i))
    (hproj : ∀ a b, word P p a = word P p b ↔ pslConjugateOrInverse (M.deck a) (M.deck b))

local notation "E" => markedReferenceDeckEquiv

theorem power {Λ : SurfaceGroup} {x y : Deck Λ} (h : pslConjugateOrInverse x y) (m : ℤ) :
    pslConjugateOrInverse (x ^ m) (y ^ m) := by
  obtain ⟨g,h|h⟩ := h
  · refine ⟨g,Or.inl ?_⟩
    rw [h,conj_zpow]
  refine ⟨g,Or.inr ?_⟩
  rw [h,conj_zpow,inv_zpow]

include hQ in
theorem conjugated (i : Fin p) (m : ℤ) :
    ∃ d : Deck S.val, M.deck ((P.generator (i.castAdd n)) ^ m) =
      d * (Q.generator i) ^ m * d⁻¹ ∨ M.deck ((P.generator (i.castAdd n)) ^ m) =
      d * (Q.generator i) ^ (-m) * d⁻¹ := by
  have h := power (pslConjugateOrInverse_equivalence.symm
    (pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact (hQ i)))) m
  rw [map_zpow,zpow_neg]
  exact h

include hQ hproj in
theorem axes (N : Cover (BorderedWP.markedImage ρ) (BorderedWP.markedImage σ))
    (hN : ∀ d, N.deck (E ρ d) = E σ (M.deck d)) :
    ∀ d, IsAxial (N.deck d : PSL2) → IsAxial (d : PSL2) := by
  intro d h
  obtain ⟨d,rfl⟩ := (E ρ).surjective d
  rw [hN] at h
  have hn : M.deck d ≠ 1 := by
    intro he
    rw [he,map_one,Subgroup.coe_one] at h
    exact axial_ne_one h rfl
  have hne : (E ρ d : PSL2) ≠ 1 := by
    intro he
    have hd : d = 1 := (E ρ).injective ((Subtype.ext he).trans (E ρ).map_one.symm)
    exact hn (hd ▸ M.deck.map_one)
  by_contra ht
  have hp := (parabolic_iff_not_axial_of_deck (BorderedWP.markedImage ρ) _
    (E ρ d).property hne).mpr ht
  obtain ⟨i,c,m,hL,hm,hd⟩ := (ρ.property.cusps d).mp hp
  induction i using Fin.addCases with
  | right i =>
    have hb : word P p d = word P p 1 :=
      (word_one P p _).mpr (by
        rw [hd]
        apply Subgroup.Normal.conj_mem inferInstance
        refine Subgroup.zpow_mem _ ?_ m
        exact Subgroup.subset_normalClosure ⟨_,Nat.le_add_right p i.val,rfl⟩)
    have h' := (hproj 1 d).mp hb.symm
    rw [map_one] at h'
    obtain ⟨c,h'|h'⟩ := h'
    · exact hn (by simpa using h')
    exact hn (by simpa using h')
  | left i =>
    rw [Fin.append_left] at hL
    apply parabolic_not_axial _ h
    apply (σ.property.cusps (M.deck d)).mpr
    rw [hd,map_mul,map_mul,map_inv]
    obtain ⟨d,h'|h'⟩ := conjugated M hQ i m
    · refine ⟨i,M.deck c * d,m,hL,hm,?_⟩
      rw [h']
      group
    refine ⟨i,M.deck c * d,-m,hL,neg_ne_zero.mpr hm,?_⟩
    rw [h']
    group

include hQ hproj in
theorem seam_axial (v : Deck R.val) (hv : word P p v ≠ word P p 1)
    (hq : ∀ i : Fin p, ∀ m : ℤ,
      word P p v ≠ word P p ((P.generator (i.castAdd n)) ^ m)) :
    IsAxial (E σ (M.deck v) : PSL2) := by
  have hn : (E σ (M.deck v) : PSL2) ≠ 1 := by
    intro he
    have hm : M.deck v = 1 := (E σ).injective ((Subtype.ext he).trans (E σ).map_one.symm)
    apply hv
    apply (hproj v 1).mpr
    rw [hm,map_one]
    exact pslConjugateOrInverse_equivalence.refl _
  by_contra h
  have hp := (parabolic_iff_not_axial_of_deck (BorderedWP.markedImage σ) _
    (E σ (M.deck v)).property hn).mpr h
  obtain ⟨i,c,m,_,_,he⟩ := (σ.property.cusps _).mp hp
  apply hq i m
  apply (hproj _ _).mpr
  rw [map_zpow]
  have h₁ : pslConjugateOrInverse ((Q.generator i) ^ m) (M.deck v) := ⟨c,Or.inl he⟩
  exact pslConjugateOrInverse_equivalence.trans (pslConjugateOrInverse_equivalence.symm h₁)
    (power (pslConjugateOrInverse_equivalence.symm
      (pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact (hQ i)))) m)

theorem seam_marked (a : PSLAxis R.val) (ha : Embedded a) :
    ∃ b : PSLAxis (BorderedWP.markedImage ρ), b.deck = E ρ a.deck ∧ Embedded b := by
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let u := fun _ : Fin 1 => a
  have hu : IsSimpleCut R.val u := ⟨fun _ => ha,fun i j h => (h (Subsingleton.elim _ _)).elim⟩
  obtain ⟨b,hb,hs⟩ := exists_geometrically_transported_simple_axes R.val
    (BorderedWP.markedImage ρ) u hu (E ρ) F hF
    (fun _ => marked_reference_axis_is_axial ρ l a)
  exact ⟨b 0,hb 0,hs.1 0⟩

theorem reads (N : Cover (BorderedWP.markedImage ρ) (BorderedWP.markedImage σ))
    (hN : ∀ d, N.deck (E ρ d) = E σ (M.deck d))
    (hr : ∀ a b, word P p a = word P p b ↔ pslConjugateOrInverse (M.deck a) (M.deck b))
    (b d : Deck R.val) :
    word P p b = word P p d ↔ pslConjugateOrInverse (N.deck (E ρ b)) (N.deck (E ρ d)) := by
  rw [hN,hN,hr]
  refine ⟨pslConjugateOrInverse_map (E σ), fun h => ?_⟩
  simpa only [MulEquiv.symm_apply_apply] using pslConjugateOrInverse_map (E σ).symm h

def SegmentBound {Λ Δ : SurfaceGroup} (N : Cover Λ Δ) : Prop :=
  ∀ a : PSLAxis Λ, N.deck a.deck ≠ 1 → IsAxial (N.deck a.deck : PSL2) →
    (∀ u, N.deck u = N.deck a.deck → a.period ≤ physicalLength (u : PSL2)) →
    Short N a.axis

variable (N : Cover (BorderedWP.markedImage ρ) (BorderedWP.markedImage σ))
    (hN : ∀ d, N.deck (E ρ d) = E σ (M.deck d))
    (hAx : ∀ d, IsAxial (N.deck d : PSL2) → IsAxial (d : PSL2))
    (hd : IsLocalHomeomorph N.develop) (hs : SegmentBound N)

set_option maxHeartbeats 1000000 in
-- Orient the target lift to the candidate word before invoking the translated distance estimate.
include hproj hN hAx hd hs in
theorem minimum_simple (d : Deck R.val)
    (ht : ∃ A : PSLAxis (BorderedWP.markedImage σ), A.deck = N.deck (E ρ d) ∧ Embedded A)
    (v : ReferenceUnorientedWord R)
    (hv : CuspDefect.projection P p v = word P p d)
    (hpos : 0 < TightWords.length (toMarkedClass ρ) v)
    (hle : ∀ w, CuspDefect.projection P p w = word P p d →
      0 < TightWords.length (toMarkedClass ρ) w →
      TightWords.length (toMarkedClass ρ) v ≤ TightWords.length (toMarkedClass ρ) w) :
    TightWords.Simple P v := by
  obtain ⟨b, hb⟩ := Quot.exists_rep v
  have hw : referenceUnorientedWord b = v := hb
  rw [← hw] at hv hpos hle ⊢
  obtain ⟨A,hA,ha⟩ := ht
  have hh : pslConjugateOrInverse A.deck (N.deck (E ρ b)) := by
    rw [hA]
    exact pslConjugateOrInverse_equivalence.symm ((reads ρ σ M N hN hproj b d).mp hv)
  obtain ⟨B,hB,hb'⟩ := orient A ha _ hh
  have hprim (a : Deck R.val) (m : ℕ) (hm : 2 ≤ m) : a ^ m ≠ b := by
    intro he
    apply B.primitive (N.deck (E ρ a)) m hm
    rw [← map_pow,← map_pow,he,hB]
  rw [TightWords.physical] at hpos
  obtain ⟨a,he⟩ := make ρ b hprim ((TightWords.positive_axial ρ b).mp hpos)
  have hAB : N.deck a.deck = B.deck := by rw [he,hB]
  have hax : IsAxial (N.deck a.deck : PSL2) := by
    rw [hAB]
    exact ⟨B.axis,B.isometry,B.period,B.period_pos,B.translates⟩
  have hn : N.deck a.deck ≠ 1 := by
    rw [hAB]
    exact fun h => B.primitive 1 2 le_rfl (by rw [one_pow,h])
  have hmin (u) (hu : N.deck u = N.deck a.deck) : a.period ≤ physicalLength (u : PSL2) := by
    obtain ⟨z,rfl⟩ := (E ρ).surjective u
    have hz : word P p z = word P p d := by
      apply (reads ρ σ M N hN hproj z d).mpr
      rw [hu,he]
      exact (reads ρ σ M N hN hproj b d).mp hv
    have hp : 0 < TightWords.length (toMarkedClass ρ) (referenceUnorientedWord z) := by
      rw [TightWords.physical]
      exact (TightWords.positive_axial ρ z).mpr (hAx (E ρ z) (hu.symm ▸ hax))
    have h := hle (referenceUnorientedWord z) hz hp
    rw [TightWords.physical,TightWords.physical] at h
    have ht : physicalLength (a.deck : PSL2) = a.period :=
      pslWaistLength_eq_period _ _ a.isometry _ a.period_pos a.translates
    rw [← ht,he]
    exact h
  have hsimple := simple_of_developed N hd a (hs a hn hax hmin) B hAB hb'
  exact original_simple ρ a hsimple b he.symm

include hQ hN in
theorem boundary_target (i : Fin p)
    (hp : 0 < TightWords.length (toMarkedClass ρ)
      (referenceUnorientedWord (P.generator (i.castAdd n)))) :
    ∃ A : PSLAxis (BorderedWP.markedImage σ),
      A.deck = N.deck (E ρ (P.generator (i.castAdd n))) ∧ Embedded A := by
  have hi : 0 < L i := by
    have h := ρ.property.nonnegative (i.castAdd n)
    rw [Fin.append_left] at h
    by_contra! hn
    have hzero : IsParabolicPSL (ρ.val.hom (P.generator (i.castAdd n))) :=
      (ρ.property.cusps _).mpr ⟨_,1,1,by rw [Fin.append_left]; exact le_antisymm hn h,
        one_ne_zero,by group⟩
    rw [TightWords.physical] at hp
    exact parabolic_not_axial hzero ((TightWords.positive_axial ρ _).mp hp)
  obtain ⟨A,hA,ha⟩ := boundary_embedded σ i hi
  apply orient A ha
  rw [hN,hA]
  exact pslConjugateOrInverse_map (E σ) (pslConjugateOrInverse_equivalence.symm
    (pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact (hQ i))))

include hQ hproj hN in
theorem seam_target (x : PSLAxis R.val) (hx : Embedded x)
    (hv : word P p x.deck ≠ word P p 1)
    (hq : ∀ i : Fin p, ∀ m : ℤ,
      word P p x.deck ≠ word P p ((P.generator (i.castAdd n)) ^ m)) :
    ∃ A : PSLAxis (BorderedWP.markedImage σ), A.deck = N.deck (E ρ x.deck) ∧ Embedded A := by
  obtain ⟨a,ha,h⟩ := seam_marked ρ x hx
  rw [← ha]
  refine straighten N a h ?_
  rw [ha,hN]
  exact seam_axial σ M hQ hproj _ hv hq

/-- A protection index names an old boundary, a seam index names its oriented deck. -/
def targetName {k : ℕ} (P : PeripheralSystem R.val (p + n)) (u : Fin k → PSLAxis R.val) :
    Fin p ⊕ Fin k → Deck R.val :=
  Sum.elim (fun i => P.generator (i.castAdd n)) (fun i => (u i).deck)

include hQ hproj in
/-- A least positive representative of a protected or seam class must be simple. -/
theorem simple_minima {g k : ℕ} (pants : ReferencePants S Q g)
    (hd' : IsLocalHomeomorph M.develop)
    (u : Fin k → PSLAxis R.val) (hu : ∀ i, Embedded (u i))
    (h0 : ∀ i, word P p (u i).deck ≠ word P p 1)
    (hq : ∀ i (b : Fin p) (m : ℤ),
      word P p (u i).deck ≠ word P p ((P.generator (b.castAdd n)) ^ m))
    (z : Fin p ⊕ Fin k) (v : ReferenceUnorientedWord R)
    (hp : 0 < TightWords.length (toMarkedClass ρ) (referenceUnorientedWord (targetName P u z)))
    (hv : CuspDefect.projection P p v = word P p (targetName P u z) ∧
      0 < TightWords.length (toMarkedClass ρ) v ∧
      ∀ w, CuspDefect.projection P p w = word P p (targetName P u z) →
        0 < TightWords.length (toMarkedClass ρ) w →
        TightWords.length (toMarkedClass ρ) v ≤ TightWords.length (toMarkedClass ρ) w) :
    TightWords.Simple P v := by
  have hL (i : Fin p) : 0 ≤ L i := by
    simpa only [Fin.append_left] using ρ.property.nonnegative (i.castAdd n)
  obtain ⟨τ⟩ := exists_actual_reference_mixed_slice S Q pants L hL
  obtain ⟨T,hD,hT⟩ := remark ρ τ M hd'
  have hax := axes ρ τ M hQ hproj T hT
  have hB : SegmentBound T := fun a hn ha hmin =>
    TightFill.minimize T (TightFill.short_spectrum ρ) hax a hn ha hmin
  refine minimum_simple ρ τ M hproj T hT hax hD hB _ ?_ v hv.1 hv.2.1 hv.2.2
  cases z with
  | inl i => exact boundary_target ρ τ M hQ T hT i hp
  | inr i => exact seam_target ρ τ M hQ hproj T hT (u i) (hu i) (h0 i) (hq i)

end WP.V5.GenuineChildCut.TightMarkedCaps
end

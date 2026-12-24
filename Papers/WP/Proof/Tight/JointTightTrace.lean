import Papers.WP.Proof.Tight.JointTightHit
import Papers.WP.Proof.Tight.JointTightMarkedMinima
import Papers.WP.Proof.Tight.JointTightStatic
import Papers.WP.Proof.Local.TightPartialRead

/-! The marking transports the exact peripheral kernel. On the closed target every
nontrivial element is axial and every strict marked minimum is primitive. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightTrace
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

variable {R S : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val (0 + n)}
    (ρ : BorderedWP.MarkedRepresentation P
      (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
local notation "Λ" => BorderedWP.markedImage ρ
local notation "e₀" => TightWords.deckEquiv ρ

def kernel : Subgroup (Deck (Λ)) :=
  (Subgroup.normalClosure (Set.range fun j : Fin n => P.generator (Fin.natAdd 0 j))).map
    (e₀).toMonoidHom

def Reads (N : Cover (Λ) S.val) : Prop :=
  ∀ b d, word P 0 b = word P 0 d ↔
    pslConjugateOrInverse (N.deck ((e₀) b)) (N.deck ((e₀) d))

lemma kernel_eq (N : Cover (Λ) S.val) (hr : Reads ρ N) : kernel ρ = N.deck.ker := by
  have hf : CuspDefect.freeSet P 0 = range fun j : Fin n => P.generator (Fin.natAdd 0 j) := by
    ext z
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨⟨i.val,by omega⟩,congrArg P.generator (Fin.ext (by simp))⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,Nat.zero_le _,rfl⟩
  ext d
  obtain ⟨b,rfl⟩ := (e₀).surjective d
  rw [kernel, ← hf, MonoidHom.mem_ker]
  have h : word P 0 b = word P 0 1 ↔ N.deck ((e₀) b) = 1 := by
    rw [hr, map_one, map_one]
    constructor
    · intro h
      obtain ⟨d, hd | hd⟩ := pslConjugateOrInverse_equivalence.symm h
      · simpa using hd
      simpa using hd
    intro h
    rw [h]
    exact pslConjugateOrInverse_equivalence.refl _
  rw [← h,word_one]
  constructor
  · rintro ⟨c,hc,he⟩
    exact (e₀).injective he ▸ hc
  exact fun hb => ⟨b,hb,rfl⟩

lemma axial (Q : PeripheralSystem S.val 0) (b : Deck S.val) (hb : b ≠ 1) :
    IsAxial (b : PSL2) := by
  by_contra h
  obtain ⟨i,_⟩ := (Q.complete b).mp
    ((parabolic_iff_not_axial_of_deck S.val _ b.property
    (fun he => hb (Subtype.ext he))).mpr h)
  exact Fin.elim0 i

lemma exists_cover {g : ℕ} (Q : PeripheralSystem S.val 0)
    (D : ReferencePants R P g) (D' : ReferencePants S Q g) :
    ∃ N : Cover (Λ) S.val, Reads ρ N := by
  obtain ⟨M,_,_,hm⟩ := exists_partial_reads P Q D D'
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have ha (d : Deck (Λ)) (z : ℍ) : F.symm ((d : PSL2) • z) =
      ((e₀).symm d : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    change (d : PSL2) • z = ((e₀) ((e₀).symm d) : PSL2) • z
    rw [MulEquiv.apply_symm_apply]
  let e := M.deck.comp (e₀).symm.toMonoidHom
  let H : C(ℍ,ℍ) := ⟨M.develop ∘ F.symm,M.develop.continuous.comp F.symm.continuous⟩
  have he (d) : e ((e₀) d) = M.deck d := by
    simp only [e,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
  refine ⟨⟨e,H,?_,?_,?_⟩,?_⟩
  · intro y
    obtain ⟨d,rfl⟩ := M.onto y
    exact ⟨_,he d⟩
  · intro d z
    change M.develop (F.symm ((d : PSL2) • z)) = _
    rw [ha,M.equivariant]
    rfl
  · intro z w h
    obtain ⟨k,hk,hkw⟩ := M.fibre (F.symm z) (F.symm w) h
    refine ⟨(e₀) k, by rw [he,hk],?_⟩
    have hz := congrArg F hkw
    rw [hF,F.apply_symm_apply,F.apply_symm_apply] at hz
    exact hz
  intro b d
  change _ ↔ pslConjugateOrInverse (e ((e₀) b)) (e ((e₀) d))
  rw [he,he]
  exact (CuspDefect.projection_eq_capped P (referenceUnorientedWord b)
    (referenceUnorientedWord d)).trans (hm b d)

variable (N : Cover (BorderedWP.markedImage ρ) S.val) (hr : Reads ρ N)
include hr

lemma axes : Axes N := by
  intro d hd
  obtain ⟨b,rfl⟩ := (e₀).surjective d
  apply (TightWords.positive_axial ρ b).mp
  rw [← TightWords.physical]
  apply TightPointLaw.positive _ (append_zero_lengths 0 n)
  intro h
  have h' := (hr 1 b).mp h.symm
  rw [map_one,map_one] at h'
  obtain ⟨z,hz|hz⟩ := h'
  · exact axial_ne_one hd (congrArg Subtype.val (show N.deck ((e₀) b) = 1 by simpa using hz))
  exact axial_ne_one hd (congrArg Subtype.val (show N.deck ((e₀) b) = 1 by simpa using hz))

omit hr in
lemma period (a : PSLAxis (Λ)) :
    TightWords.length (toMarkedClass ρ) (referenceUnorientedWord ((e₀).symm a.deck)) =
      a.period := by
  rw [TightWords.physical]
  change physicalLength ((e₀) ((e₀).symm a.deck) : PSL2) = _
  rw [MulEquiv.apply_symm_apply]
  exact pslWaistLength_eq_period _ a.axis a.isometry _ a.period_pos a.translates

lemma strict (a : PSLAxis (Λ))
    (h : TightPointLaw.Minimum (toMarkedClass ρ)
      (referenceUnorientedWord ((e₀).symm a.deck))) : TightHit.Strict N a := by
  constructor
  · intro hz
    apply h.1
    apply (hr _ _).mpr
    rw [MulEquiv.apply_symm_apply, map_one, map_one, hz]
    exact pslConjugateOrInverse_equivalence.refl _
  intro u hu hl
  have he := h.2 (referenceUnorientedWord ((e₀).symm u)) ((hr _ _).mpr (by
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hu]
    exact pslConjugateOrInverse_equivalence.refl _)) (by
    rw [period, TightWords.physical]
    change physicalLength ((e₀) ((e₀).symm u) : PSL2) ≤ _
    rw [MulEquiv.apply_symm_apply]
    exact hl)
  simpa only [MulEquiv.apply_symm_apply] using pslConjugateOrInverse_map (e₀)
    (pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact he))

end WP.V5.GenuineChildCut.TightTrace
end

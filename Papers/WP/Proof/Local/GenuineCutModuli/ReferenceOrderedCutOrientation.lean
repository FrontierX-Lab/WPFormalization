import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceTupleOrbit
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Raw
import Mathlib.Algebra.Group.Conj
import Papers.WP.Proof.External.MulticurveCutData

/-! Orienting the original ordered cut replaces its unoriented-word
stabilizer by the stabilizer of the same conjugacy classes with orientation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.BorderedSource

/-- A reference axial word is distinct from its inverse in the oriented
conjugacy catalogue of the actual free source group. -/
theorem referenceAxis_not_isConj_inv {Γ : SurfaceGroup} (l : SL2Lift (Deck Γ))
    [IsCancelSMul l.group ℍ] (a : PSLAxis Γ) : ¬IsConj a.deck a.deck⁻¹ := by
  intro h
  obtain ⟨d, hd⟩ := isConj_iff.mp h
  let g := l.equivalence.symm a.deck
  let c := l.equivalence.symm d
  apply WP.Geometry.ActualOrientedPrimitive.not_conjugate_inverse_of_axis l.group g c
    a.axis a.isometry a.period a.period_pos
  · intro t
    change (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) • a.axis t = a.axis (t + a.period)
    rw [l.projects, show g = l.equivalence.symm a.deck from rfl, MulEquiv.apply_symm_apply]
    exact a.translates t
  · simpa only [g, c, map_mul, map_inv] using congrArg l.equivalence.symm hd

private def conjugacyPermutation {Γ : SurfaceGroup} (a : MulAut (Deck Γ)) :
    Equiv.Perm (ConjClasses (Deck Γ)) where
  toFun := ConjClasses.map a.toMonoidHom
  invFun := ConjClasses.map a.symm.toMonoidHom
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ d =>
      change ConjClasses.mk (a.symm (a d)) = ConjClasses.mk d
      rw [a.symm_apply_apply]
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ d =>
      change ConjClasses.mk (a (a.symm d)) = ConjClasses.mk d
      rw [a.apply_symm_apply]

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (M : GeometricMarkingGroup P)

private def geometricConjugacyPermutation : M.geometricAut →* Equiv.Perm (ConjClasses (Deck R.val)) where
  toFun a := conjugacyPermutation a.val
  map_one' := by
    apply Equiv.ext
    intro x
    induction x using Quotient.inductionOn with
    | _ d => rfl
  map_mul' a b := by
    apply Equiv.ext
    intro x
    induction x using Quotient.inductionOn with
    | _ d =>
      change ConjClasses.mk ((a.val * b.val) d) = ConjClasses.mk (a.val (b.val d))
      rfl

/-- The actual geometric mapping classes act on oriented deck conjugacy
classes by their underlying word change. -/
def markingConjugacyPermutation : MappingClass P M →* Equiv.Perm (ConjClasses (Deck R.val)) := by
  let : M.inner.Normal := M.inner_normal
  refine QuotientGroup.lift M.inner (geometricConjugacyPermutation M) (fun a ha => ?_)
  obtain ⟨d, hd⟩ := (M.inner_mem a).mp ha
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ b =>
    change ConjClasses.mk (a.val b) = ConjClasses.mk b
    rw [hd, ConjClasses.mk_eq_mk_iff_isConj]
    exact (isConj_iff.mpr ⟨d, rfl⟩).symm

instance referenceOrientedWordAction : MulAction (MappingClass P M) (ConjClasses (Deck R.val)) :=
  MulAction.compHom (ConjClasses (Deck R.val)) (markingConjugacyPermutation M)

@[simp] theorem markingClassOf_conjClass (a : M.geometricAut) (d : Deck R.val) :
    mappingClassOf P M a • ConjClasses.mk d = ConjClasses.mk (a.val d) := rfl

variable {r : ℕ} (b : Fin r → PSLAxis R.val)

local notation "J" => referenceOrderedTupleStabilizer M (fun i => (b i).deck)

/-- The oriented stabilizer inside the actual unoriented reference stabilizer. -/
def referenceOrderedOrientedStabilizer : Subgroup J :=
  MulAction.stabilizer J (fun i => ConjClasses.mk (b i).deck)

/-- The actual reversal patterns obtained by the unoriented stabilizer. -/
def ReferenceOrderedCutFlip (ε : Fin r → Bool) : Prop :=
  ∃ j : J, ∀ i, j.val • ConjClasses.mk (b i).deck =
    ConjClasses.mk (if ε i then (b i).deck⁻¹ else (b i).deck)

private theorem exists_referenceOrderedCutFlip_rep (j : J) :
    ∃ ε : Fin r → Bool, ∀ i, j.val • ConjClasses.mk (b i).deck =
      ConjClasses.mk (if ε i then (b i).deck⁻¹ else (b i).deck) := by
  classical
  have h (i : Fin r) : ∃ e : Bool, j.val • ConjClasses.mk (b i).deck =
      ConjClasses.mk (if e then (b i).deck⁻¹ else (b i).deck) := by
    let : M.inner.Normal := M.inner_normal
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective j.val
    have hc' : mappingClassOf P M c = j.val := hc
    have hFix : pslConjugateOrInverse (b i).deck (c.val (b i).deck) :=
      (markingClassOf_mem_referenceOrderedTupleStabilizer M (fun i => (b i).deck) c).mp
        ((hc').symm ▸ j.property) i
    obtain ⟨d, hd | hd⟩ := hFix
    · refine ⟨false, ?_⟩
      rw [← hc', markingClassOf_conjClass]
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨d, hd.symm⟩)).symm
    · refine ⟨true, ?_⟩
      rw [← hc', markingClassOf_conjClass]
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨d, hd.symm⟩)).symm
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

/-- The index of the oriented stabilizer counts exactly the geometrically
realized per-edge reversals, with a single bit per original cut. -/
def referenceOrderedOrientationEquiv (l : SL2Lift (Deck R.val)) [IsCancelSMul l.group ℍ] :
    J ⧸ referenceOrderedOrientedStabilizer M b ≃ {ε : Fin r → Bool // ReferenceOrderedCutFlip M b ε} := by
  let t := fun i => ConjClasses.mk (b i).deck
  let e := MulAction.orbitEquivQuotientStabilizer J t
  refine e.symm.trans (Equiv.ofBijective (fun ε : {ε : Fin r → Bool // ReferenceOrderedCutFlip M b ε} =>
    (⟨fun i => ConjClasses.mk (if ε.val i then (b i).deck⁻¹ else (b i).deck), by
      obtain ⟨j, hj⟩ := ε.property
      exact ⟨j, funext hj⟩⟩ : MulAction.orbit J t)) ?_).symm
  constructor
  · intro u v h
    apply Subtype.ext
    funext i
    have he := congrFun (congrArg Subtype.val h) i
    cases hu : u.val i <;> cases hv : v.val i
    · rfl
    · exfalso
      apply referenceAxis_not_isConj_inv l (b i)
      exact ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa only [hu, hv, Bool.false_eq_true,
        ite_false, ite_true] using he)
    · exfalso
      apply referenceAxis_not_isConj_inv l (b i)
      exact ConjClasses.mk_eq_mk_iff_isConj.mp (by simpa only [hu, hv, Bool.false_eq_true,
        ite_false, ite_true] using he.symm)
    · rfl
  · rintro ⟨w, j, rfl⟩
    obtain ⟨ε, hε⟩ := exists_referenceOrderedCutFlip_rep M b j
    exact ⟨⟨ε, j, hε⟩, Subtype.ext (funext fun i => (hε i).symm)⟩

/-- When the actual marking reversals have been identified with the physical
cut descriptor symmetries, the covering index is the original descriptor's
factor. -/
theorem referenceOrderedOrientation_card_eq_of_flip (l : SL2Lift (Deck R.val)) [IsCancelSMul l.group ℍ]
    (D : WP.External.MulticurveCutData n r)
    (hFlip : ∀ ε, ReferenceOrderedCutFlip M b ε ↔ D.FlipPreserves ε) :
    Nat.card (J ⧸ referenceOrderedOrientedStabilizer M b) = D.orientationStabilizerIndex := by
  exact Nat.card_congr ((referenceOrderedOrientationEquiv M b l).trans (Equiv.subtypeEquivRight hFlip))

end WP.V5.GenuineChildCut

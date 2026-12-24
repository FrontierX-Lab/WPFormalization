import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Mathlib.Topology.Semicontinuity.Basic

/-! The original unoriented geometric word orbit and its Borel strict
length counts on the existing fixed external boundary moduli space. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)
open WP.V5.Local.WPSource (GeometricMarkingGroup)

def ReferenceUnorientedWord (R : CofiniteSurfaceGroup) :=
  Quot (pslConjugateOrInverse (Γ:=R.val))

def referenceUnorientedWord {R : CofiniteSurfaceGroup} (a : Deck R.val) :
    ReferenceUnorientedWord R := Quot.mk _ a

def ReferenceWordOrbit {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (M : GeometricMarkingGroup P) (b : Deck R.val) :=
  range (fun a : M.geometricAut => referenceUnorientedWord (a.val b))

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (M : GeometricMarkingGroup P) (b : Deck R.val)

private def wordAct (a : MulAut (Deck R.val)) : ReferenceUnorientedWord R → ReferenceUnorientedWord R :=
  Quot.lift (fun d => referenceUnorientedWord (a d))
    (fun _ _ h => Quot.sound (pslConjugateOrInverse_map a h))

private theorem wordAct_mk (a : MulAut (Deck R.val)) (d : Deck R.val) :
    wordAct a (referenceUnorientedWord d) = referenceUnorientedWord (a d) := rfl

private def wordOrbitAct (a : M.geometricAut) : ReferenceWordOrbit M b ≃ ReferenceWordOrbit M b where
  toFun d := ⟨wordAct a.val d.val,by
    obtain ⟨c,hc⟩ := d.property
    refine ⟨a*c,?_⟩
    rw [←hc,wordAct_mk]
    rfl⟩
  invFun d := ⟨wordAct a.val.symm d.val,by
    obtain ⟨c,hc⟩ := d.property
    refine ⟨a⁻¹*c,?_⟩
    rw [←hc,wordAct_mk]
    rfl⟩
  left_inv d := by
    apply Subtype.ext
    change wordAct a.val.symm (wordAct a.val d.val) = d.val
    generalize d.val = x
    induction x using Quot.ind with
    | _ q =>
      change referenceUnorientedWord (a.val.symm (a.val q)) = referenceUnorientedWord q
      rw [MulEquiv.symm_apply_apply]
  right_inv d := by
    apply Subtype.ext
    change wordAct a.val (wordAct a.val.symm d.val) = d.val
    generalize d.val = x
    induction x using Quot.ind with
    | _ q =>
      change referenceUnorientedWord (a.val (a.val.symm q)) = referenceUnorientedWord q
      rw [MulEquiv.apply_symm_apply]

def referenceWordLength (ρ : BorderedWP.MarkedRepresentation P L) :
    ReferenceUnorientedWord R → ℝ :=
  Quot.lift (fun d => physicalLength (ρ.val.hom d)) (by
    rintro a d ⟨c,h | h⟩
    · rw [h,map_mul,map_mul,map_inv,physicalLength_conjugate]
    · rw [h,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv])

@[simp] theorem referenceWordLength_mk (ρ : BorderedWP.MarkedRepresentation P L) (a : Deck R.val) :
    referenceWordLength ρ (referenceUnorientedWord a) = physicalLength (ρ.val.hom a) := rfl

private theorem referenceWordLength_marking_conjugacy
    (ρ σ : BorderedWP.MarkedRepresentation P L)
    (a : MulAut (Deck R.val)) (u : PSL2)
    (hu : ∀ d, σ.val.hom d = u⁻¹ * ρ.val.hom (a d) * u)
    (w : ReferenceUnorientedWord R) :
    referenceWordLength σ w = referenceWordLength ρ (wordAct a w) := by
  induction w using Quot.ind with
  | _ d =>
    change physicalLength (σ.val.hom d) = physicalLength (ρ.val.hom (a d))
    rw [hu, show u⁻¹ * ρ.val.hom (a d) * u = u⁻¹ * ρ.val.hom (a d) * (u⁻¹)⁻¹ by simp,
      physicalLength_conjugate]

/-- The length statistic sums each actual unoriented free word once, on the
ordinary geometric marked orbit. It descends to the fixed-vector moduli
quotient by literal reindexing of the orbit. -/
def referenceOrbitLengthTest (F : ℝ → ℝ≥0∞) :
    BorderedWP.Moduli P L → ℝ≥0∞ :=
  Quot.lift (fun ρ : BorderedWP.MarkedRepresentation P L =>
    ∑' w : ReferenceWordOrbit M b, F (referenceWordLength ρ w.val)) (by
    intro ρ σ h
    obtain ⟨a,ha,u,hu⟩ := h
    let A : M.geometricAut := ⟨a,(M.geometric_mem a).mpr ha⟩
    symm
    calc
      (∑' w : ReferenceWordOrbit M b, F (referenceWordLength σ w.val)) =
          ∑' w : ReferenceWordOrbit M b, F (referenceWordLength ρ (wordOrbitAct M b A w).val) := by
        apply tsum_congr
        intro w
        exact congrArg F (referenceWordLength_marking_conjugacy ρ σ a u hu w.val)
      _ = ∑' w : ReferenceWordOrbit M b, F (referenceWordLength ρ w.val) :=
        (wordOrbitAct M b A).tsum_eq (fun w : ReferenceWordOrbit M b => F (referenceWordLength ρ w.val)))

@[simp] theorem referenceOrbitLengthTest_toModuli (F : ℝ → ℝ≥0∞)
    (ρ : BorderedWP.MarkedRepresentation P L) :
    referenceOrbitLengthTest M b F (BorderedWP.toModuli ρ) =
      ∑' w : ReferenceWordOrbit M b, F (referenceWordLength ρ w.val) := rfl

private theorem referenceWordLength_isOpen_lt (w : ReferenceUnorientedWord R) (c : ℝ) :
    IsOpen {ρ : BorderedWP.MarkedRepresentation P L | referenceWordLength ρ w < c} := by
  induction w using Quot.ind with
  | _ d =>
    have hEq :
        {ρ : BorderedWP.MarkedRepresentation P L | referenceWordLength ρ (referenceUnorientedWord d) < c} =
        ⋃ z : ℍ, {ρ : BorderedWP.MarkedRepresentation P L | dist z (ρ.val.hom d • z) < c} := by
      ext ρ
      change physicalLength (ρ.val.hom d) < c ↔ _
      have hBelow : BddBelow (range (fun z : ℍ => dist z (ρ.val.hom d • z))) :=
        ⟨0,fun _ ⟨_,hz⟩ => hz ▸ dist_nonneg⟩
      rw [physicalLength,csInf_lt_iff hBelow ⟨_,mem_range_self UpperHalfPlane.I⟩]
      constructor
      · rintro ⟨_,⟨z,rfl⟩,hz⟩
        exact mem_iUnion.mpr ⟨z,hz⟩
      · intro h
        obtain ⟨z,hz⟩ := mem_iUnion.mp h
        exact ⟨_,mem_range_self z,hz⟩
    change IsOpen {ρ : BorderedWP.MarkedRepresentation P L |
      referenceWordLength ρ (referenceUnorientedWord d) < c}
    rw [hEq]
    apply isOpen_iUnion
    intro z
    have hEval : Continuous (fun ρ : Representation R => ρ.hom d) :=
      (continuous_apply d).comp continuous_induced_dom
    exact isOpen_lt (continuous_const.dist ((hEval.comp continuous_subtype_val).smul continuous_const))
      continuous_const

/-- Marked-orbit counts for an open upper length cutoff are Borel on the whole
literal positive-boundary moduli space. The proof uses all original
representations and the quotient topology. -/
theorem referenceOrbitLengthTest_lt_lowerSemicontinuous (c : ℝ) :
    LowerSemicontinuous
      (referenceOrbitLengthTest (L:=L) M b (fun t => if t < c then 1 else 0)) := by
  classical
  let f := referenceOrbitLengthTest (L:=L) M b (fun t => if t < c then 1 else 0)
  let q := BorderedWP.toModuli (P:=P) (L:=L)
  change LowerSemicontinuous f
  have hMarked : LowerSemicontinuous (f ∘ q) := by
    change LowerSemicontinuous (fun ρ : BorderedWP.MarkedRepresentation P L =>
      ∑' w : ReferenceWordOrbit M b, if referenceWordLength ρ w.val < c then (1 : ℝ≥0∞) else 0)
    apply lowerSemicontinuous_tsum
    intro w
    have h := (referenceWordLength_isOpen_lt (P:=P) (L:=L) w.val c).lowerSemicontinuous_indicator
      (show (0 : ℝ≥0∞) ≤ 1 from zero_le_one)
    convert h using 1
    funext ρ
    simp only [Set.indicator_apply,mem_ofPred_eq]
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hMarked ⊢
  intro y
  exact hq.1.isOpen_preimage.mp (hMarked y)

theorem referenceOrbitLengthTest_lt_measurable (c : ℝ) :
    Measurable (referenceOrbitLengthTest (L:=L) M b (fun t => if t < c then 1 else 0)) :=
  (referenceOrbitLengthTest_lt_lowerSemicontinuous M b c).measurable

end WP.V5.Local.BorderedSource

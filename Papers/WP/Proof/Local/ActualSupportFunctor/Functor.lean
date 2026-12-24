import Papers.WP.Proof.Local.ActualCutFibres.QuotientRegularity
import Papers.WP.Proof.Local.SupportFibreConjugacy.QuotientValue

/-! The original ACTUAL support fibre, with both its group Borel property and
its ONE-conjugator invariance supplied by their actual proofs. No observable,
statistical bound, family, or source-specific measurability is a new input.
The TWO normal total-moduli regularity obligations remain explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.ActualSupportFunctor
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.FN
open WP.V5.ActualCutFibres

/-- The literal original unnormalized Dirichlet area-times-angle fibre.
Every order, including zero, and infinite complete-cover area are retained. -/
def actualFibre (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) : CoreGroup → ℝ≥0∞ :=
  JointSupport.supportCoordinateFibre R j (fun p => f p.2)

theorem measurable_actualFibre (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) : Measurable (actualFibre R j f) :=
  JointSupport.measurable_supportCoordinateFibre R j (fun p => f p.2)
    (hf.comp measurable_snd)

theorem actualFibre_conjugacy (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (Gamma Delta : CoreGroup) (C : PSL2)
    (hC : Gamma.val.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.val.group) :
    actualFibre R j f Gamma=actualFibre R j f Delta :=
  SupportFibreConjugacy.supportCoordinateFibre_conjugacy Gamma Delta C hC R j f hf

section Total
variable {Q : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem Q.val n)

/-- One function on the original TOTAL quotient, genuinely well defined by
actual full support-fibre conjugacy; no arbitrary family of representatives. -/
def totalActualFibre (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) (Z : Set (Fin n)) : TotalModuli P Z → ℝ≥0∞ :=
  totalModuliScalar P (actualFibre R j f) (actualFibre_conjugacy R j f hf) Z

/-- Exact raw representative formula, not a value assigned by a decoder. -/
theorem totalActualFibre_mk (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (hf : Measurable f) (Z : Set (Fin n)) (rho : TotalRepresentation P Z) :
    totalActualFibre P R j f hf Z (Quot.mk _ rho)=
      actualFibre R j f (totalRepresentedCoreGroup P rho) := rfl

/-- Evaluate the actual fibre on the representative of the original quotient point. -/
def totalActualFibreOnRepresentative (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (Z : Set (Fin n)) (t : TotalModuli P Z) : ℝ≥0∞ :=
  actualFibre R j f (totalRepresentedCoreGroup P (Quot.out t))

theorem totalActualFibreOnRepresentative_eq (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (Z : Set (Fin n)) (t : TotalModuli P Z) :
    totalActualFibreOnRepresentative P R j f Z t = totalActualFibre P R j f hf Z t :=
  (totalActualFibre_mk P R j f hf Z (Quot.out t)).symm.trans
    (congrArg (totalActualFibre P R j f hf Z) (Quot.out_eq t))

/-- Unconditional own RAW-family Borel result: actual image-group and actual
support-fibre measurability are proved, with no raw standard-Borel premise. -/
theorem measurable_rawActualFibre (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (Z : Set (Fin n)) :
    @Measurable (TotalRepresentation P Z) ℝ≥0∞
      (borel (TotalRepresentation P Z)) inferInstance
      (fun rho : TotalRepresentation P Z => actualFibre R j f (totalRepresentedCoreGroup P rho)) :=
  (measurable_actualFibre R j f hf).comp (totalGroupMapBorel_proved P Z)

/-- The remaining normal geometric regularity is explicit and unproved.
Neither hypothesis is a paper statistic, bound, support-fibre property or
substitute for the actual Borel and conjugacy proofs consumed above. -/
theorem measurable_totalActualFibre_of_standard_sources (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (Z : Set (Fin n))
    (hRaw : RawTotalStandardBorelTarget P Z)
    (hSep : UnmarkedTotalSeparatedTarget P Z) :
    @Measurable (TotalModuli P Z) ℝ≥0∞ (borel (TotalModuli P Z)) inferInstance
      (fun X : TotalModuli P Z => totalActualFibre P R j f hf Z X) :=
  totalScalar_measurable_of_standard_sources P (actualFibre R j f)
    (actualFibre_conjugacy R j f hf) (measurable_actualFibre R j f hf) Z hRaw hSep

/-- Same TOTAL function restricts to the exact original fixed-length lift. -/
theorem totalActualFibre_moduliSlice (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    {Z : Set (Fin n)} (L : LengthFace n Z) (X : BorderedWP.Moduli P L.val) :
    totalActualFibre P R j f hf Z (moduliSlice P L X)=
      moduliScalar P (actualFibre R j f) (actualFibre_conjugacy R j f hf) L.val X :=
  totalModuliScalar_moduliSlice P (actualFibre R j f) (actualFibre_conjugacy R j f hf) L X
end Total
end WP.V5.ActualSupportFunctor

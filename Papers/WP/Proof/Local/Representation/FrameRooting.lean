import Papers.WP.Proof.Local.Representation.QuotientArea
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Basic

/-! Explicit area/frame measures from actual Dirichlet coordinates. These are
fixed formulas, not arbitrary law fields. Their parametric measurability and
identification with normalized quotient Haar measure are recorded separately
as classical representation obligations, with no supplied proof or instance. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory Topology
namespace WP.V5.Local.Representation
open WP.V5.Local

/-- Actual rotation matrices; their PSL₂ period is π, while their SL₂ period is 2π. -/
def rotation (theta : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos theta, Real.sin theta; -Real.sin theta, Real.cos theta], by
    simp [Matrix.det_fin_two, ← pow_two, Real.cos_sq_add_sin_sq]⟩

@[simp] theorem rotation_smul_I (theta : ℝ) : rotation theta • UpperHalfPlane.I = UpperHalfPlane.I := by
  change Matrix.SpecialLinearGroup.mapGL ℝ (rotation theta) • UpperHalfPlane.I = UpperHalfPlane.I
  apply (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (by simp)).mpr
  constructor
  · change Real.cos theta = Real.cos theta
    rfl
  · change Real.sin theta = -(-Real.sin theta)
    simp

/-- The normalized angular fiber measure. This does not assert that the
one-dimensional rotation subgroup itself has positive three-dimensional Haar mass. -/
def rotationAngleLaw : Measure ℝ :=
  (ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ico 0 Real.pi)

theorem rotationAngleLaw_isProbability : IsProbabilityMeasure rotationAngleLaw := by
  constructor
  rw [rotationAngleLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos))
    ENNReal.ofReal_ne_top

@[fun_prop] theorem continuous_rotation : Continuous rotation := by
  apply continuous_induced_rng.mpr
  change Continuous (fun theta : ℝ => !![Real.cos theta, Real.sin theta; -Real.sin theta, Real.cos theta])
  fun_prop

/-- Actual Iwasawa/model-frame coordinates with root z and normalized angle. -/
def modelFrame (p : ℍ × ℝ) : PSL2 :=
  (QuotientGroup.mk (UpperHalfPlane.toSL2R p.1) : PSL2) *
    (QuotientGroup.mk (rotation p.2) : PSL2)

@[fun_prop] theorem continuous_modelFrame : Continuous modelFrame := by
  have hq : Continuous (QuotientGroup.mk : SL(2, ℝ) → PSL2) := QuotientGroup.continuous_mk
  exact ((hq.comp UpperHalfPlane.continuous_toSL2R).comp continuous_fst).mul
    ((hq.comp continuous_rotation).comp continuous_snd)

@[simp] theorem modelFrame_smul_I (p : ℍ × ℝ) : modelFrame p • UpperHalfPlane.I = p.1 := by
  simp only [modelFrame, mul_smul, mk_smul, rotation_smul_I, UpperHalfPlane.toSL2R_smul_I]

/-- A concrete candidate for the rotation-mass-one Haar normalization on PSL₂:
area upstairs times normalized angular measure, pushed through modelFrame. -/
def modelFrameHaar : Measure PSL2 :=
  (volume.prod rotationAngleLaw).map modelFrame

/-- The true frame quotient set Γ\PSL₂, before any measure identification theorem. -/
def FrameBundle (Γ : SurfaceGroup) := MulAction.orbitRel.Quotient (Deck Γ) PSL2

instance (Γ : SurfaceGroup) : TopologicalSpace (FrameBundle Γ) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient (Deck Γ) PSL2))
instance (Γ : SurfaceGroup) : MeasurableSpace (FrameBundle Γ) := borel (FrameBundle Γ)
instance (Γ : SurfaceGroup) : BorelSpace (FrameBundle Γ) := ⟨rfl⟩

def frameProjection (Γ : SurfaceGroup) : PSL2 → FrameBundle Γ := Quotient.mk _

@[fun_prop] theorem continuous_frameProjection (Γ : SurfaceGroup) : Continuous (frameProjection Γ) :=
  continuous_quotient_mk'

/-- Exact coordinates for the fiber measure used by all subsequent root formulas. -/
def frameCoordinateMeasure (Γ : SurfaceGroup) : Measure (ℍ × ℝ) :=
  (volume.restrict (dirichletDomain Γ)).prod rotationAngleLaw

/-- Actual quotient-frame measure formula; its mass is to be identified with area Γ. -/
def frameMeasure (Γ : SurfaceGroup) : Measure (FrameBundle Γ) :=
  (frameCoordinateMeasure Γ).map (frameProjection Γ ∘ modelFrame)

theorem frameMeasure_univ (Γ : SurfaceGroup) :
    frameMeasure Γ Set.univ = area Γ Set.univ := by
  let := rotationAngleLaw_isProbability
  rw [frameMeasure, Measure.map_apply
    ((continuous_frameProjection Γ).comp continuous_modelFrame).measurable MeasurableSet.univ]
  have hu : rotationAngleLaw Set.univ = 1 := measure_univ
  rw [Set.preimage_univ, frameCoordinateMeasure, ← Set.univ_prod_univ, Measure.prod_prod,
    hu, mul_one, Measure.restrict_apply_univ]
  exact (area_univ Γ).symm

def normalizedFrameMeasure (Γ : SurfaceGroup) : Measure (FrameBundle Γ) :=
  (area Γ Set.univ)⁻¹ • frameMeasure Γ

theorem normalizedFrameMeasure_isProbability (Γ : CofiniteSurfaceGroup) :
    IsProbabilityMeasure (normalizedFrameMeasure Γ.val) := by
  constructor
  change (area Γ.val Set.univ)⁻¹ * frameMeasure Γ.val Set.univ = 1
  rw [frameMeasure_univ]
  exact ENNReal.inv_mul_cancel Γ.property.1 Γ.property.2

/-- Read the actual ambient deck subgroup in the chosen root frame. -/
def readModelFrame (Γ : SurfaceGroup) (p : ℍ × ℝ) : SubgroupState :=
  frameConjugate (modelFrame p) Γ.val

/-- The explicit finite-area rooted-frame group-law formula. The same actual
Dirichlet area and same angle normalization occur in frameMeasure and areaRootLaw. -/
def rootedFrameLaw (Γ : CofiniteSurfaceGroup) : Measure SubgroupState :=
  (area Γ.val Set.univ)⁻¹ • (frameCoordinateMeasure Γ.val).map (readModelFrame Γ.val)

/-- This is a specification of classical measurability/normalization obligations
for these fixed formulas, not an inhabited interface or a theorem of local WP limits. -/
def ParametricRootingSpecification : Prop :=
  Measurable (fun Γ : CofiniteSurfaceGroup => rootedFrameLaw Γ) ∧
  (∀ Γ : CofiniteSurfaceGroup, IsProbabilityMeasure (rootedFrameLaw Γ)) ∧
  (∀ Γ : CofiniteSurfaceGroup,
    frameMeasure Γ.val Set.univ = area Γ.val Set.univ) ∧
  (∀ Γ : SurfaceGroup, Measurable (readModelFrame Γ))

/-- A native Markov-kernel representation conditional on the explicit classical
measurability proof. No inhabitant of that specification is supplied here. -/
def rootingKernelFromSpecification (h : ParametricRootingSpecification) :
    ProbabilityTheory.Kernel CofiniteSurfaceGroup SubgroupState where
  toFun := rootedFrameLaw
  measurable' := h.1

theorem rootingKernel_isMarkov (h : ParametricRootingSpecification) :
    ProbabilityTheory.IsMarkovKernel (rootingKernelFromSpecification h) :=
  ⟨h.2.1⟩

end WP.V5.Local.Representation

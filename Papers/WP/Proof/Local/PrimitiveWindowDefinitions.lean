import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Topology.Algebra.Group.Quotient

/-! Actual PSL₂(R) holonomy windows. These definitions use the quotient group and
its actual action on the Poincaré upper half-plane. They do not construct a
random surface law, a carrier, or a measurable pointed-ball moduli space. -/

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open MeasureTheory Set Topology

namespace WP.V5.Local

/-- The effective orientation-preserving group in the paper, not SL₂(R). -/
abbrev PSL2 := PSL(2, ℝ)

/-- The actual Möbius action, factored through the natural inclusion into PGL₂(R). -/
def act (a : PSL2) (z : ℍ) : ℍ :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL a • z

/-- The displacement is measured in Mathlib's actual hyperbolic metric. -/
def displacement (a : PSL2) : ℝ := dist UpperHalfPlane.I (act a UpperHalfPlane.I)

/-- The closed displacement window; the angle coordinate remains part of the element. -/
def window (R : ℝ) : Set PSL2 := {a | displacement a ≤ R}

/-- Ambient primitivity excludes the identity and every proper positive power in Γ. -/
def IsPrimitiveIn (Γ : Subgroup PSL2) (a : PSL2) : Prop :=
  a ∈ Γ ∧ a ≠ 1 ∧ ∀ (b : PSL2), b ∈ Γ → ∀ m : ℕ, 2 ≤ m → b ^ m ≠ a

/-- Torsion-freeness in the paper's sense. This does not assume injectivity of
all power maps, which would be a stronger typeclass for general nonabelian groups. -/
def TorsionFree (Γ : Subgroup PSL2) : Prop :=
  ∀ (a : Γ) (m : ℕ), 0 < m → a ^ m = 1 → a = 1

/-- Both primitive orientations and parabolics are retained. -/
def primitiveWindow (Γ : Subgroup PSL2) (R : ℝ) : Set PSL2 :=
  {a | IsPrimitiveIn Γ a ∧ a ∈ window R}

/-- The quotient uses its genuine Hausdorff topology: the center is closed. -/
instance sl2Center_isClosed :
    IsClosed (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) := by
  rw [Subgroup.coe_center, ← Set.centralizer_univ]
  exact Set.isClosed_centralizer Set.univ

instance : T2Space PSL2 := inferInstance

/-- The Borel structure is that of the actual quotient topology on PSL₂(R). -/
instance : MeasurableSpace PSL2 := borel PSL2

instance : BorelSpace PSL2 := ⟨rfl⟩

/-- The primitive atomic counting measure is defined without assuming its
finiteness. Uniform finiteness is a separate mathematical theorem. -/
def primitiveCountingMeasure (Γ : Subgroup PSL2) (R : ℝ) : Measure PSL2 :=
  Measure.count.restrict (primitiveWindow Γ R)


/-- The precise lifting data that would compare the old effective free SL₂
surface model with a given PSL₂ group. This is only a specification; no existence
or realized isometry/area equivalence is asserted by declaring it. -/
structure SL2Lift (Γ : Subgroup PSL2) where
  group : Subgroup SL(2, ℝ)
  equivalence : group ≃* Γ
  projects : ∀ a : group,
    (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) = (equivalence a : PSL2)

end WP.V5.Local

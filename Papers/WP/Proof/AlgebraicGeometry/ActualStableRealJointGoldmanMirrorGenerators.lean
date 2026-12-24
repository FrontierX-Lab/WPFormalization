import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorResidue

/-! Vertical reflection sends the positive orientation of every cusp to its inverse. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'
local notation "J₀" => UpperHalfPlane.J

open WP.Geometry.HyperbolicModel.Axial.AxisClassification

theorem mirror_unipotent :
    reflectingPSL (proj (unipotent 1)) = (proj (unipotent 1))⁻¹ := by
  rw [← mirror_proj, ← map_inv]
  apply congrArg proj
  symm
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change (unipotent 1).val * mirror (unipotent 1).val = 1
  rw [mirror_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem mirror_negative {a : PSL2} (ha : PositiveParabolicPSL a) :
    ¬ PositiveParabolicPSL (reflectingPSL a) := by
  intro hb
  obtain ⟨t, ht⟩ := isConj_iff.mp ha
  have he : IsConj (proj (unipotent 1))⁻¹ (reflectingPSL a) := by
    refine isConj_iff.mpr ⟨reflectingPSL t, ?_⟩
    rw [← mirror_unipotent, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg reflectingPSL ht
  exact Filling.negative_inverse (show PositiveParabolicPSL (proj (unipotent 1)) from
    IsConj.refl _) (hb.trans he.symm)

theorem mirror_generators (B : ClassicalFNCoordinates D 0)
    (p : ∀ i, PositiveParabolicPSL (P.generator i : PSL2))
    (e : MulAut (Deck G.val)) (r s : BorderedWP.MarkedRepresentation P 0)
    (h : ∀ a, s.val.hom a = reflectingPSL (r.val.hom (e a)))
    (he : ∀ i, IsConj (P.generator i) (e (P.generator i)) ∨
      IsConj (P.generator i)⁻¹ (e (P.generator i))) :
    ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)) := by
  intro i
  refine (he i).resolve_left fun hi => ?_
  have ha : ForwardEnd P (e (P.generator i)) := ⟨i, hi⟩
  have hb := Filling.positive_orientation s B p i
  rw [h] at hb
  exact mirror_negative (ha.positive B r p) hb

theorem mirror_peripheral (e : MulAut (Deck G.val))
    (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i))) {b : Word}
    (hb : Peripheral P b) : IsConj b⁻¹ (e b) := by
  obtain ⟨i, d, rfl | rfl⟩ := hb
  · obtain ⟨t, ht⟩ := isConj_iff.mp (he i)
    refine isConj_iff.mpr ⟨e d * t * d⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, ← ht]
    group
  obtain ⟨t, ht⟩ := isConj_iff.mp (he i)
  refine isConj_iff.mpr ⟨e d * t * d⁻¹, ?_⟩
  rw [map_mul, map_mul, map_inv, map_inv, ← ht]
  group

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

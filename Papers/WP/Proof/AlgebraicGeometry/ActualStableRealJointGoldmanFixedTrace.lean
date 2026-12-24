import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCaps

/-! Fixed trace and determinant force an infinitesimal conjugation off the center. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


theorem nonscalar (A : SL₂) (h : proj A ≠ 1)
    (hb : A 0 1 = 0) (hc : A 1 0 = 0) : A 1 1 - A 0 0 ≠ 0 := by
  intro he
  have hd := sub_eq_zero.mp he
  have hf := A.property
  rw [Matrix.det_fin_two,hb,hc,hd,zero_mul,sub_zero,← sq] at hf
  apply h
  rcases sq_eq_one_iff.mp hf with hp|hp
  · have ha : A = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb,hc,hd,hp]
    rw [ha,map_one]
  have ha : A = -1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb,hc,hd,hp]
  rw [ha]
  exact (projective_class_neg_eq _).trans (map_one proj)

theorem commuting_square {A E : Mat} {p q r : ℝ}
    (ht : E 0 0 + E 1 1 = 0)
    (h₁ : E 0 0 = A 1 0 * q - A 0 1 * r)
    (h₂ : E 0 1 = A 0 1 * p + (A 1 1 - A 0 0) * q)
    (h₃ : E 1 0 = -(A 1 0 * p) - (A 1 1 - A 0 0) * r) :
    ∃ X : Mat, E = X * A - A * X := by
  refine ⟨!![p,q;r,0],?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> linarith

theorem tangent_orbit (A : SL₂) (E : Mat) (h : proj A ≠ 1)
    (ht : E 0 0 + E 1 1 = 0)
    (hd : E 0 0 * A 1 1 + A 0 0 * E 1 1 - (E 0 1 * A 1 0 + A 0 1 * E 1 0) = 0) :
    ∃ X : Mat, E = X * A.val - A.val * X := by
  have he : (A 1 1 - A 0 0) * E 0 0 = A 1 0 * E 0 1 + A 0 1 * E 1 0 := by
    linear_combination hd - (A 0 0) * ht
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have ha := nonscalar A h hb hc
      have hp : E 0 0 = 0 := by
        rw [hb,hc,zero_mul,zero_mul,zero_add] at he
        exact (mul_eq_zero.mp he).resolve_left ha
      apply commuting_square (p := 0) (q := E 0 1 / (A 1 1 - A 0 0))
        (r := -E 1 0 / (A 1 1 - A 0 0)) ht
      · simp [hb,hc,hp]
      · rw [mul_zero,zero_add,mul_div_cancel₀ _ ha]
      rw [mul_zero,neg_zero,zero_sub,mul_div_cancel₀ _ ha,neg_neg]
    apply commuting_square (p := -E 1 0 / A 1 0) (q := E 0 0 / A 1 0) (r := 0) ht
    · rw [mul_zero,sub_zero,mul_div_cancel₀ _ hc]
    · rw [hb,zero_mul,zero_add,← mul_div_assoc,he,hb,zero_mul,add_zero,
        mul_div_cancel_left₀ _ hc]
    rw [mul_zero,sub_zero,mul_div_cancel₀ _ hc,neg_neg]
  apply commuting_square (p := E 0 1 / A 0 1) (q := 0) (r := -E 0 0 / A 0 1) ht
  · rw [mul_zero,zero_sub,mul_div_cancel₀ _ hb,neg_neg]
  · rw [mul_zero,add_zero,mul_div_cancel₀ _ hb]
  field_simp
  linarith only [he]

theorem jet_cob (A : SL₂) (U : Mat)
    (hh : ∃ X : Mat, U * A.val = X * A.val - A.val * X) :
    ∃ X : Mat, U = X - act (proj A) X := by
  obtain ⟨X,hX⟩ := hh
  refine ⟨X,?_⟩
  have ht := congrArg (fun M => M * (A⁻¹).val) hX
  simp only [sub_mul,mul_assoc U,mul_assoc X,mul_inv,mul_one] at ht
  rwa [act_proj]

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

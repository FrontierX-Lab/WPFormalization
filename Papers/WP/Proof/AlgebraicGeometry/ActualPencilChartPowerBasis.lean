import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFractionExhaustion
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineBasis

/-! The homogeneous frame gives an actual power basis, over the given ground
field, in the affine chart of the second section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι κ : Type} (p : X ⟶ Spec (CommRingCat.of K))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "R" => actualPositivePowerPencilCoordinate O u

private theorem mul_identity {A : Type} [CommRing A] (x z T : A)
    (n d k : ℕ) (h : d + k ≤ n) :
    x * T ^ d * (z * T) ^ k * T ^ (n - (d + k)) = x * z ^ k * T ^ n := by
  have he : T ^ n = T ^ d * T ^ k * T ^ (n - (d + k)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le h]
  rw [he, mul_pow]
  ring

theorem ratio_window (t s : L 1) (i : ι) :
    restrict (onWindow O u t i) (R t s) * chart p O u t i (e 1 t) =
      chart p O u t i (e 1 s) := by
  have h := fraction_eval p O u t 1 ⟨e 1 s, ⟨s, rfl⟩⟩ i
  rw [pow_one] at h
  exact h

variable {d : κ → ℕ} {o : κ}

abbrev Frame.generator {M : Type} [CommRing M] [Algebra K M] {T : ℕ → Submodule K M}
    {a b : M} (E : Frame K T a b d o) (i : κ) : T (d i) := ⟨E.v i, E.mem i⟩

theorem primitive_unit (s t : L 1) (B : Frame K G (e 1 s) (e 1 t) d o)
    (z : L 1) :
    fraction p O u z (d o) (Frame.generator B o) = 1 := by
  apply onWindow_ext O u z
  intro i
  apply ((denominator_unit p O u z i).pow (d o)).mul_right_cancel
  rw [fraction_eval, show (Frame.generator B o).val = 1 from B.unit,
    map_one, map_one, B.degree_zero, pow_zero, mul_one]

theorem fraction_monomial (s t : L 1) (B : Frame K G (e 1 s) (e 1 t) d o)
    (n : ℕ) (r : Monomial d n) :
    fraction p O u t n (B.basis n r) =
      fraction p O u t (d r.val.1) (Frame.generator B r.val.1) * R t s ^ r.val.2 := by
  apply onWindow_ext O u t
  intro i
  apply ((denominator_unit p O u t i).pow n).mul_right_cancel
  rw [fraction_eval, B.apply, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow]
  have hx := fraction_eval p O u t (d r.val.1) (Frame.generator B r.val.1) i
  rw [show (Frame.generator B r.val.1).val = B.v r.val.1 from rfl] at hx
  rw [← hx, ← ratio_window p O u t s i]
  exact mul_identity _ _ _ _ _ _ r.property

/-- The functions vᵢ/tᵈⁱ times powers of s/t form a basis of the entire affine chart. -/
theorem chart_basis (s t : L 1) (B : Frame K G (e 1 s) (e 1 t) d o)
    [Finite ι] [X.IsSeparated]
    (hO : ∀ i, IsAffineOpen (O i)) (hu : ∀ i j, IsUnit (u i j)) :
    PencilLift.ChartBasis p (R t s)
      (fun j => fraction p O u t (d j) (Frame.generator B j)) := by
  let _ : Algebra K Γ(X, D t) := (affineGroundConstants p (D t)).hom.toAlgebra
  exact B.affine_readout (read p O u t) (R t s)
    (fun j => fraction p O u t (d j) (Frame.generator B j))
    (read_injective p O u hO s t B) (read_exhaustive p O u hO hu t)
    (fraction_monomial p O u s t B)

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSimple
import Papers.WP.Proof.Geometry.KleinMobiusFormula

/-! A translated normal chord meets a radial line exactly across a change of sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


open WP.Geometry.HyperbolicGaussBonnet

def excess (s : ℝ) (z : ℍ) := Complex.normSq (z : ℂ) - Real.exp s ^ 2

theorem excess_ray (s t r : ℝ) :
    excess s (fermiPoint t r) = Real.exp r ^ 2 - Real.exp s ^ 2 := by
  rw [excess, Complex.normSq_apply]
  change Real.exp r * Real.sinh t / Real.cosh t * (Real.exp r * Real.sinh t / Real.cosh t) +
    Real.exp r / Real.cosh t * (Real.exp r / Real.cosh t) - _ = _
  field_simp
  linear_combination -(Real.exp r)^2 * Real.cosh_sq_sub_sinh_sq t

theorem re_strict (s : ℝ) : StrictMono fun t => (fermiPoint t s).re := by
  intro t u h
  change Real.exp s * Real.sinh t / Real.cosh t < Real.exp s * Real.sinh u / Real.cosh u
  rw [div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  have he := mul_pos (Real.exp_pos s) (Real.sinh_pos_iff.mpr (sub_pos.mpr h))
  rw [Real.sinh_sub] at he
  linarith

theorem excess_fraction (s : ℝ) (A : SL(2, ℝ)) :
    ∃ (a b : ℝ) (d : ℝ → ℝ), (∀ t, 0 < d t) ∧ ∀ t,
      excess s (A • fermiPoint t s) * d t = a + b * (fermiPoint t s).re := by
  let d := fun t => Complex.normSq (UpperHalfPlane.denom (A : GL (Fin 2) ℝ) (fermiPoint t s))
  let a := A 0 0 ^ 2 * Real.exp s ^ 2 + A 0 1 ^ 2 -
    Real.exp s ^ 2 * (A 1 0 ^ 2 * Real.exp s ^ 2 + A 1 1 ^ 2)
  let b := 2 * (A 0 0 * A 0 1 - Real.exp s ^ 2 * A 1 0 * A 1 1)
  have hp (t : ℝ) : 0 < d t := UpperHalfPlane.normSq_denom_pos _ (fermiPoint t s).im_ne_zero
  refine ⟨a,b,d,hp,?_⟩
  intro t
  change (Complex.normSq (((A : GL (Fin 2) ℝ) • fermiPoint t s : ℍ) : ℂ) - _) * _ = _
  rw [normSq_mobius_smul, sub_mul, div_mul_cancel₀ _ (hp t).ne']
  have he := excess_ray s t s
  simp only [excess, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at he
  simp [a,b,d,UpperHalfPlane.num,UpperHalfPlane.denom,Complex.normSq_apply]
  linear_combination (A 0 0 ^ 2 - Real.exp s ^ 2 * A 1 0 ^ 2) * he

end WP.Geometry.HyperbolicGaps.Normal

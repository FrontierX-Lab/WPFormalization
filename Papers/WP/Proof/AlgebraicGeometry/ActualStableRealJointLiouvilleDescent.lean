import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDensity

/-! A log density for the canonical metric defines global geodesic curvature on the fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C)


def locus (C : Relative.Cover ι J x) (i : ι) (z : ℂ) :=
  (x, z) ∈ tsupport (C.weight i i) ∨
    ∃ j, z ∈ (C.change i j).coord.source ∨ z ∈ (C.change j i).coord.target

def Hyperbolic (A : Curvature C) (φ : ι → E × ℂ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (φ i)) ∧ ∀ i z, locus C i z →
    Equation Z (asComplex (φ i)) (x, z) ∧
    ∀ u v, coefficients (A.form i) u v (x, z) = -hessian (product J) (φ i) u v (x, z)

namespace Hyperbolic

variable {A} {φ : ι → E × ℂ → ℝ} {i j : ι} {z : ℂ}

theorem square_eq (h : Hyperbolic A φ) (hi : locus C i z) (u v : E) :
    second A u v i z =
      twoTwo (hessian (product J) (φ i)) (hessian (product J) (φ i))
        (hor u) (hor v) a₀ b₀ (x, z) := by
  simp only [second,twoTwo,(h.2 i z hi).2,neg_mul_neg]

theorem vertical_eq (h : Hyperbolic A φ) (hi : locus C i z) :
    coefficients (A.form i) a₀ b₀ (x, z) = Real.exp (φ i (x, z)) / π := by
  have ha : product J a₀ = b₀ := Prod.ext (map_zero J) (mul_one _)
  have hb : product J b₀ = -a₀ := Prod.ext ((map_zero J).trans neg_zero.symm) Complex.I_mul_I
  have hh := hessian_rotate (product J) (h.1 i) a₀ a₀ (x := (x, z)) (by rw [ha,hb])
  have hz : pair (product J) a₀ = Z := Prod.ext rfl ha
  rw [ha,hz,(h.2 i z hi).1.2.2.self_of_nhds,area_ofReal,Complex.ofReal_re] at hh
  rw [(h.2 i z hi).2,hh,neg_div,neg_neg]

theorem ratio (h : Hyperbolic A φ) (hi : locus C i z) (u v : E) :
    coefficients (A.form i) a₀ b₀ (x, z) * residual J (φ i) u v (x, z) =
      -(π / 2) * second A u v i z := by
  rw [h.vertical_eq hi,h.square_eq hi]
  have he := coefficient_square J (h.1 i) u v _ (h.2 i z hi).1
  dsimp only at he
  field_simp
  linear_combination he / 2

theorem agree (h : Hyperbolic A φ) (u v : E) (hz : z ∈ (C.change i j).coord.source) :
    residual J (φ i) u v (x, z) = residual J (φ j) u v (x, (C.change i j).coord z) := by
  have hi : locus C i z := Or.inr ⟨j,Or.inl hz⟩
  have hj : locus C j ((C.change i j).coord z) :=
    Or.inr ⟨i,Or.inr ((C.change i j).coord.map_source hz)⟩
  have hp : 0 < coefficients (A.form i) a₀ b₀ (x, z) := by
    rw [h.vertical_eq hi]
    positivity
  apply mul_left_cancel₀ hp.ne'
  rw [h.ratio hi,second_change A _ _ hz, first_change A hz, mul_assoc _ _ (residual _ _ _ _ _),
    h.ratio hj]
  ring

def descent (h : Hyperbolic A φ) (u v : E) : Plane.Field (fibre C) where
  val i := Relative.restrict x (residual J (φ i) u v)
  smooth i := (residual_smooth J (h.1 i) u v).comp (contDiff_const.prodMk contDiff_id)
  agree _ _ _ hz := h.agree u v hz

end Hyperbolic

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

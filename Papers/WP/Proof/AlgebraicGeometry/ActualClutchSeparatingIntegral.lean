import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingCutoff
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCharts

/-! The pairing with ordered separating boundary charts uses one product integral per chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces

local notation "pt" => Spec (CommRingCat.of ℂ)
variable {g h m n d e : ℕ} {ι κ : Type}
    {Y : ι → Family g (m + 1)} {Z : κ → Family h (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e}
    {i : Index Y} {j : Index Z} {x : Model d} {y : Model e}
    {N M : ℕ} (U : FiniteCover P N) (V : FiniteCover Q M)
    (R : P.Pairs) (S : Q.Pairs)

open MeasureTheory WP.Geometry.Cohomology

variable (α : (realDiagram R).closedForms (2 * d)) (β : (realDiagram S).closedForms (2 * e))

def density (a : Fin N) (b : Fin M) (z : RealModel d × RealModel e) : ℝ :=
  normalized U V a b z.1 z.2 *
    α.val.val (U.piece a).target z.1 (Pi.basisFun ℝ (Fin (2 * d))) *
    β.val.val (V.piece b).target z.2 (Pi.basisFun ℝ (Fin (2 * e)))

theorem density_eq (a : Fin N) (b : Fin M) :
    density U V R S α β a b = fun z : RealModel d × RealModel e =>
      Collision.coefficient R U rfl α.val a z.1 * Collision.coefficient S V rfl β.val b z.2 := by
  funext z
  rw [density,normalized_eq U V R S,mul_assoc _ _ (α.val.val _ _ _),
    mul_comm ((V.normalized S b).realWeight z.2),
    ← mul_assoc,mul_assoc _ ((V.normalized S b).realWeight z.2)]
  rfl

theorem integrable (a : Fin N) (b : Fin M) :
    Integrable (density U V R S α β a b) (volume.prod volume) := by
  rw [density_eq]
  exact (Collision.coefficient_integrable R U rfl α.val a).mul_prod
    (Collision.coefficient_integrable S V rfl β.val b)

def integral : ℝ :=
  ∑ a, ∑ b, ∫ z, density U V R S α β a b z ∂(volume.prod volume)

theorem factor :
    integral U V R S α β =
      U.pair R (((realDiagram R).exactForms (2 * d)).mkQ α) *
      V.pair S (((realDiagram S).exactForms (2 * e)).mkQ β) := by
  rw [integral,U.pair_mk R α,V.pair_mk S β, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [density_eq,integral_prod_mul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

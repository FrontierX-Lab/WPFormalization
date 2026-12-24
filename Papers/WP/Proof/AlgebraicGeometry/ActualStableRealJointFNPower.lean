import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreContractionWedge

/-! Pointwise powers of two-forms and the square-zero expansion for an area summand. -/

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

open ComplexEtale.Collision.FibrePatch
variable {d e : ℕ}
abbrev Alt (d k : ℕ) := ModelForm (RealModel d) k

def power (α : Alt d 2) : (j : ℕ) → Alt d (2*j)
  | 0 => actualRealContinuousFormOne (RealModel d)
  | j + 1 => actualRealContinuousWedge (2*j) 2 (power α j) α

theorem power_pullback (A : RealModel e →L[ℝ] RealModel d) (α : Alt d 2) (j : ℕ) :
    power (α.compContinuousLinearMap A) j = (power α j).compContinuousLinearMap A := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [power, ih, actualRealContinuousWedge_compContinuousLinearMap]
    rfl

private theorem transport_inj {p q : ℕ} (h : p = q) (a b : Alt d p)
    (hab : (h ▸ a : Alt d q) = (h ▸ b : Alt d q)) : a = b := by
  subst q
  exact hab

local notation "W" => actualRealContinuousWedge

theorem wedge_exchange {p : ℕ} (a : Alt d p) (β γ : Alt d 2) :
    W (p+2) 2 (W p 2 a β) γ = W (p+2) 2 (W p 2 a γ) β := by
  apply transport_inj (Nat.add_assoc p 2 2)
  have h : W 2 2 β γ = W 2 2 γ β := by
    have h := actualRealContinuousWedge_comm β γ
    norm_num at h
    exact h
  exact (actualRealContinuousWedge_assoc a β γ).trans
    ((congrArg (W p 4 a) h).trans (actualRealContinuousWedge_assoc a γ β).symm)

theorem wedge_nil {p : ℕ} (a : Alt d p) {β : Alt d 2} (h : W 2 2 β β = 0) :
    W (p+2) 2 (W p 2 a β) β = 0 := by
  apply transport_inj (Nat.add_assoc p 2 2)
  refine (actualRealContinuousWedge_assoc a β β).trans ?_
  rw [h,map_zero]

theorem power_add_nil (α β : Alt d 2) (h : W 2 2 β β = 0) (j : ℕ) :
    power (α + β) (j+1) =
      power α (j+1) + ((j : ℝ)+1) • W (2*j) 2 (power α j) β := by
  induction j with
  | zero =>
    simp only [power,Nat.cast_zero,zero_add,one_smul,map_add]
  | succ j ih =>
    rw [power,ih]
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply]
    have h₁ : W (2*(j+1)) 2 (W (2*j) 2 (power α j) β) α =
        W (2*(j+1)) 2 (power α (j+1)) β := wedge_exchange (power α j) β α
    have h₂ : W (2*(j+1)) 2 (W (2*j) 2 (power α j) β) β = 0 := wedge_nil (power α j) h
    rw [h₁,h₂,
      smul_zero,add_zero,Nat.cast_succ]
    simp only [power,add_smul,one_smul]
    abel

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

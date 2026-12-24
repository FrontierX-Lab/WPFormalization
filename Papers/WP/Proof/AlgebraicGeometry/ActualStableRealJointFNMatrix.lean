import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLiouville

/-! Matrices of the actual pointwise differential forms in arbitrary real frames. -/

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
open ComplexEtale.Collision
variable {d e : ℕ}

open Matrix

theorem swap_pair (α : Alt d 2) (x y : RealModel d) : α ![x,y] = -α ![y,x] := by
  have h : ![y,x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x,y] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ α.toAlternatingMap.map_swap ![y,x] (show (0 : Fin 2) ≠ 1 by decide)

def bilinear (α : Alt d 2) : LinearMap.BilinForm ℝ (RealModel d) :=
  LinearMap.mk₂ ℝ (fun x y => α ![x,y])
    (fun x y z => α.toAlternatingMap.map_vecCons_add ![z] x y)
    (fun c x z => α.toAlternatingMap.map_vecCons_smul ![z] c x)
    (fun x y z => by
      rw [swap_pair,swap_pair α x y,swap_pair α x z,← neg_add]
      exact congrArg Neg.neg (α.toAlternatingMap.map_vecCons_add ![x] y z))
    (fun c x z => by
      rw [swap_pair,swap_pair α x z,smul_neg]
      exact congrArg Neg.neg (α.toAlternatingMap.map_vecCons_smul ![x] c z))

theorem bilinear_injective : Function.Injective (bilinear (d := d)) := by
  intro α β h
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact congrArg (fun z : LinearMap.BilinForm ℝ (RealModel d) => z (v 0) (v 1)) h

variable {I : Type} [Fintype I] [DecidableEq I]

def gram (b : Module.Basis I ℝ (RealModel d)) (α : Alt d 2) : Matrix I I ℝ :=
  LinearMap.BilinForm.toMatrix b (bilinear α)

theorem gram_injective (b : Module.Basis I ℝ (RealModel d)) :
    Function.Injective (gram b) :=
  (LinearMap.BilinForm.toMatrix b).injective.comp bilinear_injective

theorem gram_apply (b : Module.Basis I ℝ (RealModel d)) (α : Alt d 2) (i j : I) :
    gram b α i j = α ![b i,b j] := by
  rw [gram,LinearMap.BilinForm.toMatrix_apply]
  rfl

theorem gram_pullback (b : Module.Basis I ℝ (RealModel d)) (α : Alt d 2)
    (A : RealModel d →L[ℝ] RealModel d) :
    let J := LinearMap.toMatrix b b A.toLinearMap
    gram b (α.compContinuousLinearMap A) = Jᵀ * gram b α * J := by
  have h : bilinear (α.compContinuousLinearMap A) =
      (bilinear α).comp A.toLinearMap A.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change α (A ∘ ![x,y]) = α ![A x,A y]
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold gram
  rw [h]
  exact LinearMap.BilinForm.toMatrix_comp b b _ _ _

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLeviOrientation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNBound

/-! Interleaved standard coordinates and their strictly positive Hermitian square. -/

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

namespace Boundary
open SmoothCurves SmoothCurves.PositiveLevi Matrix
open scoped MatrixOrder ComplexOrder

variable {d : ℕ} {A B : Alt d 2}
local notation "J" => SmoothCurves.rotation d
local notation "X" => RealModel d

theorem standard_rotate (u v : X) : standard d ![J u,J v] = standard d ![u,v] := by
  rw [standard_complex, standard_complex, complex_rotation, complex_rotation]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_I]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_mul_mul_comm,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem standard_square (u : X) :
    standard d ![u,J u] = ∑ i, Complex.normSq (complexify d u i) := by
  rw [standard_complex,complex_rotation,dotProduct,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.star_apply,Complex.mul_im,Complex.normSq_apply,mul_comm]

theorem standard_positive {u : X} (h : u ≠ 0) : 0 < standard d ![u,J u] := by
  have hn : complexify d u ≠ 0 := by
    exact fun hu => h ((complexify d).injective (hu.trans (map_zero _).symm))
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  rw [standard_square]
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨k,Finset.mem_univ k,Complex.normSq_pos.mpr hk⟩

theorem standard_nonneg (u : X) : 0 ≤ standard d ![u,J u] := by
  rw [standard_square]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

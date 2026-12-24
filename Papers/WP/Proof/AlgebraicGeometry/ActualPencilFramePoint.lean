import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameProducts
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTableSchemeRing

/-! Every homogeneous frame gives a point of the affine parameter scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A}
    {s t : A}
namespace Frame

variable (B : Frame K G s t d o)


open Table
variable [GradedAlgebra G] [Fintype ι] [DecidableEq ι]

theorem triple (i j k : ι) :
    (∑ l, evalPair s t (∑ a, entry B.table i j a * entry B.table a k l) * B.v l) =
      B.v i * B.v j * B.v k := by
  simp only [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm, ← B.products i j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, B.products]

theorem good : Good o B.table := by
  rintro (⟨i,j⟩ | (⟨i,j,k⟩ | ⟨i,j,k,l⟩))
  · rw [equation, sub_eq_zero]
    apply B.detects (entry B.table o i) (fun r => if i = r then 1 else 0) _ j
    rw [B.products, B.unit, one_mul, Finset.sum_eq_single i]
    · simp
    · exact fun r _ hr => by rw [ite_eq_right (Ne.symm hr), map_zero, zero_mul]
    · simp
  · rw [equation, B.entry_comm i j, sub_self]
  · rw [equation, sub_eq_zero]
    apply B.detects (fun r => ∑ a, entry B.table i j a * entry B.table a k r)
      (fun r => ∑ b, entry B.table j k b * entry B.table i b r) _ l
    rw [B.triple, show B.v i * B.v j * B.v k = B.v j * B.v k * B.v i by ac_rfl,
      ← B.triple]
    exact Finset.sum_congr rfl fun r _ => by
      have h : ∀ b, entry B.table b i r = entry B.table i b r := fun b => B.entry_comm b i r
      simp_rw [h]

def point [Algebra ℂ K] : Coord d o →ₐ[ℂ] K := classify B.good

theorem point_apply [Algebra ℂ K] (p : Index d) : B.point (universal d o p) = B.table p :=
  classify_apply B.good _

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

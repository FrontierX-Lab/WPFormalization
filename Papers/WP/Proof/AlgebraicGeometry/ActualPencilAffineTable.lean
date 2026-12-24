import Papers.WP.Proof.AlgebraicGeometry.ActualPencilOverlapBound
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProductTable

/-! The multiplication table of a pencil in the original two affine charts.
Its coefficients are recovered directly in the second chart, and the first
chart both forces their degree bound and satisfies the companion formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {A ι : Type} [CommRing A] {d : ι → ℕ} {o : ι}

private theorem sum_bounded {D : Type} [CommRing D] [Algebra A D] [Fintype ι]
    (b : Basis (ι × ℕ) A D) (z : D) (n : ℕ) (h : ∀ p, n < d p.1 + p.2 → b.repr z p = 0) :
    ∑ t : Monomial d n, b.repr z t.val • b t.val = z := by
  classical
  let s := Finset.univ.image (Monomial.val (d := d) (n := n))
  have hs : (b.repr z).support ⊆ s := by
    intro p hp
    have hu : d p.1 + p.2 ≤ n := le_of_not_gt fun he => Finsupp.mem_support_iff.mp hp (h p he)
    exact Finset.mem_image.mpr ⟨Monomial.mk p hu, Finset.mem_univ _, rfl⟩
  have h' := b.linearCombination_repr z
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at h'
  unfold s at h'
  rw [Finset.sum_image (fun _ _ _ _ he => Monomial.ext he)] at h'
  exact h'

namespace AffineFrame

variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    {C : Coordinates X} (B : AffineFrame q C d o)

local notation "U" => C.U
local notation "V" => C.V
local notation "W" => C.U ⊓ C.V
local notation "L" => affineGroundRestriction q (inf_le_left : W ≤ U)
local notation "M" => affineGroundRestriction q (inf_le_right : W ≤ V)

def table : Table d A := by
  let _ : Algebra A Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  let b := Classical.choose B.basisV
  exact fun p => b.repr (B.y p.1.1 * B.y p.1.2) p.2.val

include B in
theorem inject_left : Function.Injective (left U V) := by
  let _ : Algebra A Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  let _ : Algebra A Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  obtain ⟨a, ha⟩ := B.basisU
  exact WindowBound.injective a ha L
    (C.affineU.isLocalization_of_eq_basicOpen C.g (homOfLE inf_le_left) C.basicU.symm)

private theorem mul_overlap (i j : ι) :
    L (B.x i * B.x j) = L C.g ^ (d i + d j) * M (B.y i * B.y j) := by
  have hx (k : ι) : L (B.x k) = L C.g ^ d k * M (B.y k) := B.match_on k
  rw [map_mul, map_mul, hx, hx, pow_add, mul_mul_mul_comm]

variable [Fintype ι]

theorem productsV (i j : ι) :
    ∑ z : Monomial d (d i + d j), affineGroundConstants q V (B.table ⟨(i,j), z⟩) *
        (B.y z.val.1 * C.f ^ z.val.2) = B.y i * B.y j := by
  let _ : Algebra A Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  let _ : Algebra A Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra A Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  obtain ⟨a, ha⟩ := B.basisU
  let b := Classical.choose B.basisV
  have hb : ∀ i n, b (i, n) = B.y i * C.f ^ n := Classical.choose_spec B.basisV
  have h := WindowBound.bounded b hb L M a ha C.reciprocal B.match_on
    (C.affineV.isLocalization_of_eq_basicOpen C.f (homOfLE inf_le_right)
      ((inf_comm U V).trans C.basicV.symm)) _ _ _ (B.mul_overlap i j)
  refine Eq.trans ?_ (sum_bounded b _ _ h)
  apply Finset.sum_congr rfl
  intro z _
  rw [Algebra.smul_def, show b z.val = _ from hb z.val.1 z.val.2]
  rfl

end AffineFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilLift

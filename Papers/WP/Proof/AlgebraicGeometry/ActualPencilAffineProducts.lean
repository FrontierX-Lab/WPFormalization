import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineTable

/-! The two complementary dehomogenizations of the finite table, and its uniqueness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {A ι : Type} [CommRing A] {d : ι → ℕ} {o : ι}

private theorem term_transform {T : Type} [CommRing T] (g f x y c : T)
    (d n k : ℕ) (h : d + k ≤ n) (hg : g * f = 1) (hx : x = g ^ d * y) :
    c * (x * g ^ (n - (d + k))) = g ^ n * (c * (y * f ^ k)) := by
  have h₁ : g ^ n * f ^ k = g ^ d * g ^ (n - (d + k)) := by
    calc
      _ = g ^ d * g ^ (n - (d + k)) * g ^ k * f ^ k := by
        rw [← pow_add, ← pow_add, show d + (n - (d + k)) + k = n by omega]
      _ = _ := by rw [mul_assoc, ← mul_pow, hg, one_pow, mul_one]
  rw [hx, ← mul_assoc c y, mul_comm _ (f ^ k), ← mul_assoc (g ^ n), h₁]
  ac_rfl

namespace AffineFrame

variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    {C : Coordinates X} (B : AffineFrame q C d o)

local notation "U" => C.U
local notation "V" => C.V
local notation "W" => C.U ⊓ C.V
local notation "L" => affineGroundRestriction q (inf_le_left : W ≤ U)
local notation "M" => affineGroundRestriction q (inf_le_right : W ≤ V)

variable [Fintype ι]

theorem productsU (i j : ι) :
    ∑ z : Monomial d (d i + d j), affineGroundConstants q U (B.table ⟨(i, j), z⟩) *
        (B.x z.val.1 * C.g ^ (d i + d j - (d z.val.1 + z.val.2))) = B.x i * B.x j := by
  apply B.inject_left
  have hx (k : ι) : left U V (B.x k) = left U V C.g ^ d k * right U V (B.y k) := B.match_on k
  rw [map_sum, map_mul, hx, hx, mul_mul_mul_comm, ← pow_add, ← map_mul, ← B.productsV,
    map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hs (c : A) : left U V (affineGroundConstants q U c) =
      right U V (affineGroundConstants q V c) := by
    exact (ConcreteCategory.congr_hom (affineGroundConstants_restrict q inf_le_left) c).trans
      (ConcreteCategory.congr_hom (affineGroundConstants_restrict q inf_le_right) c).symm
  rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, hs]
  exact term_transform _ _ _ _ _ _ _ _ z.property C.reciprocal (hx _)

theorem unique (t : Table d A)
    (h : ∀ i j, ∑ z : Monomial d (d i + d j), affineGroundConstants q V (t ⟨(i, j), z⟩) *
        (B.y z.val.1 * C.f ^ z.val.2) = B.y i * B.y j) : t = B.table := by
  classical
  let _ : Algebra A Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  let b := Classical.choose B.basisV
  have hb : ∀ i n, b (i, n) = B.y i * C.f ^ n := Classical.choose_spec B.basisV
  funext p
  rcases p with ⟨⟨i, j⟩, z⟩
  change t ⟨(i, j), z⟩ = b.coord z.val (B.y i * B.y j)
  rw [← h, map_sum, Finset.sum_eq_single z]
  · change _ = b.coord z.val (t ⟨(i, j), z⟩ • (B.y z.val.1 * C.f ^ z.val.2))
    rw [← hb, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro k _ hk
    change b.coord z.val (t ⟨(i, j), k⟩ • (B.y k.val.1 * C.f ^ k.val.2)) = 0
    rw [← hb, map_smul, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_of_ne (fun he => hk (Monomial.ext he.symm)), smul_zero]
  · simp

end AffineFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilLift

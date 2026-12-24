import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePreviousTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshPullAdapted
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneForgetfulIsoFormula

/-! The normalized determinant under arbitrary affine specialization of local frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (x : Chart F h) (y : Chart (cartesianStableFamily F t) (stableOver F t h))

open ArbitraryLogarithmic

local notation "a₀" => alongBase h t
local notation "v₀" => Transport.target a₀ x y

variable [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n)

local notation "G" => cartesianStableFamily F t
local notation "k" => stableOver F t h

theorem pull_transition [Nontrivial T]
    {s : Triple (old F h)} {w : Triple (old G k)}
    (z : x.Upgrade s) (v : y.Upgrade w) :
    (z.triple.specialize t (Nat.lt_succ_of_lt hr)).transition v.triple (Iso.refl G) =
      (previousTriple h t hr s).transition w (Iso.refl (old G k)) *
        (((a₀).q x y) ^ 2 * (a₀).p x y) :=
  Jets.transition (Iso.refl (old G k)) (Iso.refl G) ((a₀).p x y) ((a₀).q x y)
    (pull_adapted h t x y hr le_rfl z.two v.two)
    (pull_adapted h t x y hr (by decide) z.three v.three)
    (pull_adapted h t x y hr (by decide) z.four v.four)

omit [IsLocalRing R] [Algebra ℂ R] in
theorem scale_pull :
    (a₀).q x y * Units.map (Spec.preimage t).hom.toMonoidHom x.scale = y.scale :=
  Units.ext ((a₀).scale_transport x y t _ (alongBase_residue F h t))

theorem normalized_pull_transition [Nontrivial T]
    {s : Triple (old F h)} {w : Triple (old G k)}
    (z : x.Upgrade s) (v : y.Upgrade w) :
    (z.triple.specialize t (Nat.lt_succ_of_lt hr)).transition v.triple (Iso.refl G) *
        (Units.map (Spec.preimage t).hom.toMonoidHom x.scale) ^ 2 * (y.scale ^ 2)⁻¹ =
      (previousTriple h t hr s).transition w (Iso.refl (old G k)) * (a₀).p x y := by
  rw [pull_transition h t x y hr z v, ← scale_pull h t x y, mul_pow]
  apply mul_inv_eq_iff_eq_mul.mpr
  simp only [mul_assoc, mul_comm]

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne

import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshPullDeterminant
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneForgetfulComplexFrame

/-! Specialization of the actual framed relative determinant gives the marked cotangent map. -/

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

open Sections

theorem forgetful_pull_formula [Nontrivial T]
    {s : Triple (old F h)} {w : Triple (old G k)}
    (z : x.Upgrade s) (v : y.Upgrade w) :
    let r := pullback.fst F.prestable.projection t
    let he : last G ≫ r = t ≫ last F := pullback.lift_fst _ _ _
    let u := conormalMap (last F) (last G) r t he
    ((z.triple.specialize t (Nat.lt_succ_of_lt hr)).transition v.triple (Iso.refl G) *
        (Units.map (Spec.preimage t).hom.toMonoidHom x.scale) ^ 2 * (y.scale ^ 2)⁻¹ : Tˣ).val =
      ((previousTriple h t hr s).transition w (Iso.refl (old G k)) : T) *
        y.psiRead (send t u (U := ⊤) (V := ⊤) le_rfl (x.psiRead.symm 1)) := by
  intro r he u
  rw [normalized_pull_transition h t x y hr z v, Units.val_mul]
  exact congrArg (((previousTriple h t hr s).transition w (Iso.refl (old G k)) : T) * ·)
    ((a₀).conormal_factor x y t he).symm

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne

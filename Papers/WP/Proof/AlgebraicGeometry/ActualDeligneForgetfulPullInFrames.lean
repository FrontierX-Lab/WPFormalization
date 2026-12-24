import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCotangentFrameBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneForgetfulPullFormula

/-! Relative determinant comparison on a pullback in chosen marked cotangent frames. -/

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

local notation "G" => cartesianStableFamily F t
local notation "k" => stableOver F t h

open WP.Geometry.IntrinsicConormalMatching.Coherence
local notation "S" => Spec (CommRingCat.of R)
local notation "Y" => Spec (CommRingCat.of T)
local notation "i" => Fin.last n
local notation "Ψ" => markedCotangent
local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of T)
local notation "τ₀" => Spec.preimage t

variable (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))
    (s : unit (Spec (CommRingCat.of T)) ≅
      markedCotangent (cartesianStableFamily F t) (Fin.last n))

variable [IsLocalRing R] [Algebra ℂ R]

theorem normalized_pull_in_frames [Nontrivial T] (hr : 2 < 2 * g + n)
    {u : Triple (old F h)} {w : Triple (old G k)}
    (z : x.Upgrade u) (v : y.Upgrade w) :
    letI := stableMarkedCotangent_baseChangeMap_isIso F t i
    let b := asIso (stableMarkedCotangent_baseChangeMap F t i)
    (z.triple.specialize t (Nat.lt_succ_of_lt hr)).transition v.triple (Iso.refl G) *
        Units.map (τ₀).hom.toMonoidHom (x.scale ^ 2 * x.psiUnit r) * (y.scale ^ 2 * y.psiUnit s)⁻¹ =
      (previousTriple h t hr u).transition w (Iso.refl (old G k)) *
        Units.map (γ).hom.hom.toMonoidHom
        (unitIsoCoefficient (framePullback t r ≪≫ b ≪≫ s.symm)) := by
  intro b
  have hp := cotangent_pull_in_frames h t x y r s
  have ht := normalized_pull_transition h t x y hr z v
  rw [map_mul, map_pow]
  rw [mul_inv_eq_iff_eq_mul] at ht ⊢
  calc
    _ = ((z.triple.specialize t (Nat.lt_succ_of_lt hr)).transition v.triple (Iso.refl G) *
        (Units.map (τ₀).hom.toMonoidHom x.scale) ^ 2) *
          Units.map (τ₀).hom.toMonoidHom (x.psiUnit r) := by ac_rfl
    _ = (previousTriple h t hr u).transition w (Iso.refl (old G k)) *
        ((Units.map (τ₀).hom.toMonoidHom (x.psiUnit r) * (a₀).p x y) * y.scale ^ 2) := by
      rw [ht]
      ac_rfl
    _ = _ := by
      rw [hp]
      ac_rfl

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne

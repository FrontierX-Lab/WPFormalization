import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueBaseChange

/-! The marked frame factor is the canonical base change map on the actual cotangent. -/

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

theorem cotangent_pull_in_frames :
    letI := stableMarkedCotangent_baseChangeMap_isIso F t i
    let b := asIso (stableMarkedCotangent_baseChangeMap F t i)
    Units.map (τ₀).hom.toMonoidHom (x.psiUnit r) * (a₀).p x y =
      Units.map (γ).hom.hom.toMonoidHom
        (unitIsoCoefficient (framePullback t r ≪≫ b ≪≫ s.symm)) * y.psiUnit s := by
  intro b
  exact (a₀).psi_transport x y t (pullback.lift_fst _ _ _) b rfl r s

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne

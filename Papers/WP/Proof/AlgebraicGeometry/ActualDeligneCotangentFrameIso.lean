import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedPointIsoOverId
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneForgetfulIsoFormula

/-! The cotangent factor in a pair of supplied geometric frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (e : F ≅ G)

open ArbitraryLogarithmic

variable (x : Chart F h) (y : Chart G k)

local notation "a₀" => alongIso h k e
local notation "v₀" => Transport.target a₀ x y

open WP.Geometry.IntrinsicConormalMatching.Coherence

local notation "S" => Spec (CommRingCat.of R)
local notation "i" => Fin.last n
local notation "Ψ" => markedCotangent
local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of R)

variable (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))
    (s : unit (Spec (CommRingCat.of R)) ≅
      markedCotangent G (Fin.last n))

theorem cotangent_iso_in_frames :
    x.psiUnit r * (a₀).p x y =
      Units.map (γ).hom.hom.toMonoidHom
        (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom i ≪≫ s.symm)) *
        y.psiUnit s := by
  have hp := (a₀).psi_transport x y (𝟙 _) ((e.inv.marks i).trans (Category.id_comp _).symm)
    (overId e i) (overId_hom e i) r s
  rw [overId_coefficient, Spec.preimage_id] at hp
  exact hp

theorem normalized_in_frames [Nontrivial R]
    {u : Triple (old F h)} {w : Triple (old G k)}
    (z : x.Upgrade u) (v : y.Upgrade w) :
    z.triple.transition v.triple e *
        (x.scale ^ 2 * x.psiUnit r) * (y.scale ^ 2 * y.psiUnit s)⁻¹ =
      u.transition w (oldIso h k e) *
        Units.map (γ).hom.hom.toMonoidHom
        (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom i ≪≫ s.symm)) := by
  have hp := cotangent_iso_in_frames h k e x y r s
  have ht := normalized_iso_transition h k e x y z v
  rw [mul_inv_eq_iff_eq_mul] at ht ⊢
  calc
    _ = (z.triple.transition v.triple e * x.scale ^ 2) * x.psiUnit r := by ac_rfl
    _ = u.transition w (oldIso h k e) * ((x.psiUnit r * (a₀).p x y) * y.scale ^ 2) := by
      rw [ht]
      ac_rfl
    _ = _ := by
      rw [hp]
      ac_rfl

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne

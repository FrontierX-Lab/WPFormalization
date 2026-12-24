import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableStabilityOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableAuxiliaryModel

/-! Open stability locus of pointed prestable curves over arbitrary complex rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open ActualFiniteCoefficientStage
local notation "St" => actualPointedPrestableGeometricStabilitySet
variable {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}

theorem stability_open_pointed (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g (n + 1))
    (hr : 2 < 2 * g + (n + 1)) : IsOpen (St F) := by
  obtain ⟨w,P,E,hE,hm⟩ := exists_prestable_model R F
  let A := affineFiniteCoefficientAlgebra ℂ R w
  let _ : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R w
  let q := baseMap ℂ R w
  let u := actualMarkedIso_from_scalarComparison q P.projection F.projection E hE
    F.marks F.section_eq P.marks P.section_eq hm
  have he : St F = St (cartesianPrestableFamily P q) := by
    ext x
    constructor
    · intro hx K _ _ y hy
      exact (u.cartesian y F.section_eq
        (cartesianMarks_snd P.projection q P.marks P.section_eq)).automorphismEquiv.finite_iff.mp
          (hx K y hy)
    · intro hx K _ _ y hy
      exact (u.cartesian y F.section_eq
        (cartesianMarks_snd P.projection q P.marks P.section_eq)).automorphismEquiv.finite_iff.mpr
          (hx K y hy)
  rw [he, stability_change]
  exact (affine_open (R := A) P hr).preimage q.continuous

theorem stable_local_pointed [IsLocalRing R]
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g (n + 1))
    (hr : 2 < 2 * g + (n + 1)) (h : IsLocalRing.closedPoint R ∈ St F) :
    HasFiniteGeometricAutomorphisms F := by
  intro K _ _ y
  have hy := (IsLocalRing.specializes_closedPoint (y (IsLocalRing.closedPoint K))).mem_open
    (stability_open_pointed F hr) h
  exact hy K y rfl

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

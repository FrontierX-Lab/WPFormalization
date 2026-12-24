import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Mathlib.Topology.Homeomorph.Lemmas

/-! A finite actual deck-gluing quotient of a compact hyperbolic piece is
homeomorphic to its image in the SAME original surface quotient. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.CompactTopology

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.Compact

/-- The already proved continuous finite-window bijection is a genuine
homeomorphism, with no topology replacement on either side. -/
theorem isHomeomorph_windowGluingMap (Gamma : SurfaceGroup) {K : Set ℍ}
    (hK : IsCompact K) (n : ℕ)
    (hbound : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) :
    IsHomeomorph (windowGluingMap Gamma K n) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : T2Space (OrbitSurface Gamma) := native_t2Space Gamma
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_windowGluingMap Gamma K n, windowGluingMap_bijective Gamma n hbound⟩

def compactWindowHomeomorph (Gamma : SurfaceGroup) {K : Set ℍ}
    (hK : IsCompact K) (n : ℕ)
    (hbound : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) :
    WindowGluing Gamma K n ≃ₜ (projection Gamma '' K) :=
  (isHomeomorph_windowGluingMap Gamma hK n hbound).homeomorph _

/-- The whole forward map remains exactly the original finite-gluing map. -/
theorem compactWindowHomeomorph_whole (Gamma : SurfaceGroup) {K : Set ℍ}
    (hK : IsCompact K) (n : ℕ)
    (hbound : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) :
    ⇑(compactWindowHomeomorph Gamma hK n hbound) = windowGluingMap Gamma K n := rfl

theorem compactWindowHomeomorph_point (Gamma : SurfaceGroup) {K : Set ℍ}
    (hK : IsCompact K) (n : ℕ)
    (hbound : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) (x : K) :
    (compactWindowHomeomorph Gamma hK n hbound (Quotient.mk _ x)).val =
      projection Gamma x.val := rfl

/-- Every chosen lift in the original compact patch gives the same inverse
class, rather than an unrelated selected representative. -/
theorem compactWindowHomeomorph_inverse_point (Gamma : SurfaceGroup) {K : Set ℍ}
    (hK : IsCompact K) (n : ℕ)
    (hbound : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ)) (x : K) :
    (compactWindowHomeomorph Gamma hK n hbound).symm
      ⟨projection Gamma x.val, ⟨x.val, x.property, rfl⟩⟩ = Quotient.mk _ x :=
  (compactWindowHomeomorph Gamma hK n hbound).symm_apply_apply (Quotient.mk _ x)

/-- Explicit finite catalogue for the actual closed hyperbolic root ball. -/
def closedBallWindowHomeomorph (Gamma : SurfaceGroup) (n : ℕ) :
    WindowGluing Gamma (Metric.closedBall UpperHalfPlane.I (n : ℝ)) n ≃ₜ
      (projection Gamma '' Metric.closedBall UpperHalfPlane.I (n : ℝ)) :=
  compactWindowHomeomorph Gamma (isCompact_closedBall _ _) n subset_rfl

end WP.V5.Local.ConformalWitness.CompactTopology

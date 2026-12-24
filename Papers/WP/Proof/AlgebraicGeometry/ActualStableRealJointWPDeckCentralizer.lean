import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkingExtension
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkedFrickeCompactLifts

/-! The full image of a marked surface has trivial centralizer in the ambient projective group. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift


open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof

open WP.V5.Local.WPSource
open WP.V5.GenuineChildCut

variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀


open WP.V5.Local.BorderedSource WP.V5.Spectral.PantsConjugacyProof
open WP.Geometry.HyperbolicModel.Axial
local notation "q₀" => (QuotientGroup.mk' _ : SL₂ →* PSL2)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀

theorem normalized_centralizer {a b : Deck R.val}
    (hn : ActualMarkedFrickePairNormalized a b ρ) {u : PSL2}
    (hu : ∀ d, u * ρ.val.hom d * u⁻¹ = ρ.val.hom d) : u = 1 := by
  obtain ⟨l, B, hl, hB, ha, hb⟩ := hn
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective u
  apply normalized_axial_pair_projective_conjugator_eq_one l l hl hl A B B _ _ hB hB
  · change q₀ (diagonal l) = q₀ (A * diagonal l * A⁻¹)
    rw [map_mul, map_mul, map_inv, ← show ρ.val.hom a = q₀ (diagonal l) from ha]
    exact (hu a).symm
  · change q₀ B = q₀ (A * B * A⁻¹)
    rw [map_mul, map_mul, map_inv, ← show ρ.val.hom b = q₀ B from hb]
    exact (hu b).symm

theorem image_centralizer {u : PSL2} (hu : ∀ d, u * ρ.val.hom d * u⁻¹ = ρ.val.hom d) :
    u = 1 := by
  obtain ⟨a, b, _, σ, he, hn⟩ := actual_marked_fricke_normalized_pair_exists ρ
  obtain ⟨c, hc⟩ := conjugate_of_marked_class_eq σ ρ he
  have ht : c * u * c⁻¹ = 1 := by
    apply normalized_centralizer σ hn
    intro d
    have hh : σ.val.hom d = c * ρ.val.hom d * c⁻¹ := by rw [hc]; group
    rw [hh]
    calc
      _ = c * (u * ρ.val.hom d * u⁻¹) * c⁻¹ := by group
      _ = _ := by rw [hu]
  exact (MulAut.conj c).injective (ht.trans (map_one _).symm)

theorem same_conjugator {u v : PSL2}
    (he : ∀ d, u * ρ.val.hom d * u⁻¹ = v * ρ.val.hom d * v⁻¹) : u = v := by
  apply inv_mul_eq_one.mp
  apply image_centralizer ρ
  intro d
  calc
    _ = u⁻¹ * (v * ρ.val.hom d * v⁻¹) * u := by group
    _ = _ := by rw [← he]; group

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

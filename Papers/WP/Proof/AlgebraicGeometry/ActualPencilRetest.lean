import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedSpanCotangentComparison

/-! Test joint surjectivity on the pencil parameter schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open PencilGrad
variable {ι : Type} {Y : ι → Model g n}
    [∀ i, LocallyOfFinitePresentation (Y i).ground]

theorem retest (hr : 2 < 2 * g + n)
    (h : ∀ m, AtlasAt Y (models hr m).ground (models hr m).family) :
    CoversComplexCurves Y := by
  intro D
  obtain ⟨m, L, hL⟩ := complex_point hr (models_cover hr) D
  have hl : L.left = 𝟙 _ := (Category.comp_id _).symm.trans (L.comm.trans hL)
  have a := L.onCartesianFamilies
  rw [hl] at a
  have t := (h m).pull L.right hr
  rw [hL] at t
  obtain ⟨P, C, _, _, hc⟩ := t.transport (inv a ≫ (cartesianStableFamilyIdentity.app D).hom)
  obtain ⟨i, x, _⟩ := hc (IsLocalRing.closedPoint ℂ)
  exact ⟨i, P i, ⟨C i⟩, ⟨x⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice

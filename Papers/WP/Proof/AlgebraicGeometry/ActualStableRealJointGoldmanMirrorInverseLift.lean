import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanGeometricPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorModuli

/-! The inverse geometric mirror and its effect on the orientation of marked ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


namespace Reflection

open Filling.Developing.Mirror WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane

variable {n : ℕ} {G : CofiniteSurfaceGroup} (P : PeripheralSystem G.val n)
  {M : WPSource.GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P 0 M)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Word" => Deck G.val
local notation "X₀" => BorderedWP.MarkedClass P 0

variable (e : MulAut (Deck G.val)) (L : ℍ ≃ₜ ℍ)
  (hL : ∀ (a : Deck G.val) z, L ((a : PSL2) • z) = (e a : PSL2) • L z)
  (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))

include hL in
theorem inverse_lift :
    ∀ (a : Word) z, L.symm ((a : PSL2) • z) = (e.symm a : PSL2) • L.symm z := by
  intro a z
  apply L.injective
  rw [hL,e.apply_symm_apply,L.apply_symm_apply,L.apply_symm_apply]

include he in
theorem inverse_labels (i : Fin n) :
    IsConj (P.generator i)⁻¹ (e.symm (P.generator i)) := by
  obtain ⟨a,ha⟩ := isConj_iff.mp (he i)
  apply isConj_iff.mpr
  refine ⟨(e.symm a)⁻¹, ?_⟩
  apply e.injective
  simp only [map_mul,map_inv,e.apply_symm_apply,← ha]
  group

theorem inverse_orientation (ho : IsotopicToIdentity (L.trans vertical)) :
    IsotopicToIdentity (L.symm.trans vertical) := by
  have hi : IsotopicToIdentity (L.trans vertical).symm := by
    obtain ⟨F,h₀,h₁,hf,hg⟩ := ho
    exact ⟨fun t => (F t).symm,congrArg Homeomorph.symm h₀,congrArg Homeomorph.symm h₁,hg,hf⟩
  have h := reflect_isotopy _ hi
  have ht : vertical.trans ((L.trans vertical).symm.trans vertical) = L.symm.trans vertical := by
    apply Homeomorph.ext
    intro z
    change vertical (L.symm (vertical.symm (vertical z))) = _
    rw [vertical.symm_apply_apply]
    rfl
  rwa [ht] at h

theorem undo {κ τ : Raw → Raw}
    (hk : ∀ (u : Raw) (a : Word), (κ u).val.hom a = reflectingPSL (u.val.hom (e a)))
    (ht : ∀ (u : Raw) (a : Word), (τ u).val.hom a = reflectingPSL (u.val.hom (e.symm a))) :
    Function.LeftInverse τ κ := by
  intro u
  apply Subtype.ext
  have h : (τ (κ u)).val.hom = u.val.hom := by
    apply MonoidHom.ext
    intro a
    rw [ht,hk,e.apply_symm_apply,reflectingPSL_involutive]
  exact congrArg (fun g => FN.Representation.mk (R := G) g) h

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

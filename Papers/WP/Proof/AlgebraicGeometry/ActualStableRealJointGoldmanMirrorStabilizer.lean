import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorConjugation

/-! Reflection intertwines the actual mapping class action, including point stabilizers. -/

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

variable (κ τ : BorderedWP.MarkedRepresentation P 0 → BorderedWP.MarkedRepresentation P 0)
  (hk : ∀ (u : BorderedWP.MarkedRepresentation P 0) (a : Deck G.val), (κ u).val.hom a =
    reflectingPSL (u.val.hom (e a)))
  (ht : ∀ (u : BorderedWP.MarkedRepresentation P 0) (a : Deck G.val), (τ u).val.hom a =
    reflectingPSL (u.val.hom (e.symm a)))

include ht in
theorem mirror_injective :
    Function.Injective (classReflection e κ hk) := by
  have h : Function.LeftInverse (classReflection e.symm τ ht) (classReflection e κ hk) := by
    intro v
    induction v using Quot.inductionOn with
    | h u =>
      change BorderedWP.toMarkedClass (τ (κ u)) = BorderedWP.toMarkedClass u
      rw [undo P e hk ht u]
  exact h.injective

include hL he in
theorem mirror_action :
    ∃ Y : MappingClass P M ≃ MappingClass P M,
    ∀ (u : Raw) (b : MappingClass P M),
      classReflection e κ hk (C.action.smul b (BorderedWP.toMarkedClass u)) =
        C.action.smul (Y b) (BorderedWP.toMarkedClass (κ u)) := by
  obtain ⟨E,hE,hI⟩ := conjugation_lift P e L hL he M
  let _ := M.inner_normal
  let Y := QuotientGroup.congr M.inner M.inner E hI
  refine ⟨Y.toEquiv,fun u b => ?_⟩
  obtain ⟨a,hb⟩ := QuotientGroup.mk_surjective (b : M.geometricAut ⧸ M.inner)
  change mappingClassOf P M a = b at hb
  subst b
  change _ = C.action.smul (mappingClassOf P M (E a)) _
  rw [C.on_representatives,C.on_representatives,classReflection_mk]
  apply congrArg BorderedWP.toMarkedClass
  apply Subtype.ext
  have h : (κ ⟨BorderedWP.precompose P 0 a u,C.admissible a u⟩).val.hom =
      (BorderedWP.precompose P 0 (E a) (κ u)).hom := by
    apply MonoidHom.ext
    intro d
    rw [hk]
    change reflectingPSL (u.val.hom (a.val.symm (e d))) = (κ u).val.hom ((E a).val.symm d)
    rw [hk,hE]
    change _ = reflectingPSL (u.val.hom (e (e.symm (a.val.symm (e d)))))
    rw [e.apply_symm_apply]
  exact congrArg (fun g => FN.Representation.mk (R := G) g) h

include hL he hk ht in
theorem mirror_stabilizer (u : Raw) :
    Nonempty (BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass u) ≃
      BorderedWP.actualStabilizer P 0 C (BorderedWP.toMarkedClass (κ u))) := by
  obtain ⟨Y,hY⟩ := mirror_action P C e L hL he κ hk
  refine ⟨Equiv.subtypeEquiv Y (p := fun b => C.action.smul b (BorderedWP.toMarkedClass u) =
    BorderedWP.toMarkedClass u) (q := fun b => C.action.smul b (BorderedWP.toMarkedClass (κ u)) =
    BorderedWP.toMarkedClass (κ u)) ?_⟩
  intro b
  rw [← hY]
  exact (mirror_injective P e κ τ hk ht).eq_iff.symm

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

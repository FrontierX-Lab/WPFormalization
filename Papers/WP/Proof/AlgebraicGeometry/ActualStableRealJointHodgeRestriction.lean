import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalFiniteProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineFamilyGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualNativeStructureH1AffineFlatChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNeighbourhood
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Native structure-sheaf cohomology of an actual family on affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.RelativeP1 WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

theorem genus (x : S) : actualFamilyResidueGenus F.prestable.projection x = g :=
  (F.prestable.geometricFibres _ (S.fromSpecResidueField x)).genus

theorem genus_over {T : Scheme.{0}} (u : T ⟶ S) (t : T) :
    actualFamilyResidueGenus (pullback.snd F.prestable.projection u) t = g := by
  let _ : IsProper F.prestable.projection := F.prestable.proper
  exact (actualFamilyResidueGenus_pullback F.prestable.projection u t).trans (genus F _)

variable {R : Type} [CommRing R] (u : Spec (CommRingCat.of R) ⟶ S)

abbrev H1 := nativeAffineStructureCohomology (pullback.snd F.prestable.projection u) 1

/-- The original family on the composite affine chart, not a choice of an abstract fibre. -/
def change {A : Type} [CommRing A] [Algebra R A] [Module.Flat R A] :
    A ⊗[R] H1 F u ≃ₗ[A] H1 F (Spec.algebraMap R A ≫ u) := by
  let q := F.prestable.projection
  let b := Spec.algebraMap R A
  let _ : IsProper q := F.prestable.proper
  let _ : CompactSpace ↥(pullback q u) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd q u)
  let _ : (pullback q u).IsSeparated :=
    ⟨by rw [← terminal.comp_from (pullback.snd q u)]; infer_instance⟩
  exact nativeStructureH1_affineFlatChange
    ((IsPullback.of_hasPullback q (b ≫ u)).of_right' (IsPullback.of_hasPullback q u))

abbrev E := Module.Dual R (H1 F u)

/-- Local frames of the cohomology and of its dual with their evaluation pairing. -/
def Framed : Prop :=
  ∃ (s : Module.Basis (Fin g) R (H1 F u)) (t : Module.Basis (Fin g) R (E F u)),
    ∀ i j, t i (s j) = if j = i then 1 else 0

theorem frame_at (hf : Module.Finite R (H1 F u)) (hp : Module.Projective R (H1 F u))
    (hr : ∀ p : PrimeSpectrum R, Module.rankAtStalk (H1 F u) p = g)
    (p : PrimeSpectrum R) :
    ∃ a ∉ p.asIdeal, Framed F (Spec.algebraMap R (Localization.Away a) ≫ u) := by
  obtain ⟨a,ha,⟨s⟩⟩ := neighbourhood (H1 F u) g hr p
  let t := s.map (change F u (A := Localization.Away a))
  exact ⟨a,ha,t,t.dualBasis,t.dualBasis_apply_self⟩

end WP.AlgebraicGeometry.MarkedCurves.Hodge

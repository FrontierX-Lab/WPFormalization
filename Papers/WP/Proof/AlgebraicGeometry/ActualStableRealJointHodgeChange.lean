import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFunctor

/-! Compatibility of flat change of the actual family's H¹ over affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
variable {u : Spec (CommRingCat.of R) ⟶ S} {v : Spec (CommRingCat.of A) ⟶ S}

private def overChart (h : Spec.algebraMap R A ≫ u = v) :
    pullback F.prestable.projection v ⟶ pullback F.prestable.projection u :=
  (IsPullback.of_hasPullback F.prestable.projection u).lift
    (pullback.fst _ v) (pullback.snd _ v ≫ Spec.algebraMap R A)
    (by rw [pullback.condition, Category.assoc, h])

private theorem overChart_pb (h : Spec.algebraMap R A ≫ u = v) :
    IsPullback (overChart F h) (pullback.snd F.prestable.projection v)
      (pullback.snd F.prestable.projection u) (Spec.algebraMap R A) := by
  subst v
  exact (IsPullback.of_hasPullback _ _).of_right' (IsPullback.of_hasPullback _ _)

/-- Scalar extension of cohomology to a specified affine chart. -/
def changeTo [Module.Flat R A] (h : Spec.algebraMap R A ≫ u = v) :
    A ⊗[R] H1 F u ≃ₗ[A] H1 F v := by
  subst v
  exact change F u

private theorem changeTo_native [Module.Flat R A]
    [CompactSpace ↥(pullback F.prestable.projection u)]
    [IsAffineHom (pullback.diagonal (terminal.from (pullback F.prestable.projection u)))]
    (h : Spec.algebraMap R A ≫ u = v) :
    changeTo F h = nativeStructureH1_affineFlatChange (overChart_pb F h) := by
  subst v
  rfl

variable {B : Type} [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
variable {w : Spec (CommRingCat.of B) ⟶ S}

private theorem overChart_comp (h : Spec.algebraMap R A ≫ u = v)
    (k : Spec.algebraMap A B ≫ v = w) (l : Spec.algebraMap R B ≫ u = w) :
    overChart F k ≫ overChart F h = overChart F l := by
  apply (IsPullback.of_hasPullback F.prestable.projection u).hom_ext
  · simp only [overChart, Category.assoc, IsPullback.lift_fst]
  · simp only [overChart, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc]
    rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- Flat changes in a tower of affine charts agree on the original H¹ classes. -/
theorem changeTo_comp [Module.Flat R A] [Module.Flat A B] [Module.Flat R B]
    (h : Spec.algebraMap R A ≫ u = v) (k : Spec.algebraMap A B ≫ v = w)
    (l : Spec.algebraMap R B ≫ u = w) (x : H1 F u) :
    changeTo F k ((1 : B) ⊗ₜ[A] changeTo F h ((1 : A) ⊗ₜ[R] x)) =
      changeTo F l ((1 : B) ⊗ₜ[R] x) := by
  let q := F.prestable.projection
  let _ : IsProper q := F.prestable.proper
  let _ : CompactSpace ↥(pullback q u) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd q u)
  let _ : (pullback q u).IsSeparated :=
    ⟨by rw [← terminal.comp_from (pullback.snd q u)]; infer_instance⟩
  let _ : CompactSpace ↥(pullback q v) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd q v)
  let _ : (pullback q v).IsSeparated :=
    ⟨by rw [← terminal.comp_from (pullback.snd q v)]; infer_instance⟩
  rw [changeTo_native F h, changeTo_native F k, changeTo_native F l]
  exact native_comp (overChart_pb F h) (overChart_pb F k) (overChart_pb F l)
    (overChart_comp F h k l) x

/-- Reusing the same chart fixes every cohomology class. -/
theorem changeTo_self (h : Spec.algebraMap R R ≫ u = u) (x : H1 F u) :
    changeTo F h ((1 : R) ⊗ₜ[R] x) = x := by
  have h₁ := (changeTo F h).injective (changeTo_comp F h h h x)
  simpa only [TensorProduct.lid_tmul, one_smul] using
    congrArg (TensorProduct.lid R (H1 F u)) h₁

end WP.AlgebraicGeometry.MarkedCurves.Hodge

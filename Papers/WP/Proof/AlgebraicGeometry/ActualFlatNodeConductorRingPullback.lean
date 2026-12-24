import Papers.WP.Proof.AlgebraicGeometry.ActualFlatNodeNormalizationResidue
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The exact affine conductor square on an actual flat node chart is
a pullback of commutative rings, with both normalized branch residues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra
private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K
private local instance (priority := 2000) : Module (CoordinateRing K) (BranchProduct K) :=
  Algebra.toModule

variable (T : Type) [CommRing T] [Algebra (CoordinateRing K) T]

private abbrev B := T ⊗[CoordinateRing K] BranchProduct K
private abbrev C := T ⊗[CoordinateRing K] K
private abbrev i := algebraMap T (B K T)
private abbrev o := algebraMap T (C K T)
private abbrev l := actualFlatNodeNormalization_eval K T false
private abbrev r := actualFlatNodeNormalization_eval K T true
private abbrev pair := ((l K T).prod (r K T)).toRingHom
private abbrev diagonal := (RingHom.id (C K T)).prod (RingHom.id (C K T))

set_option maxHeartbeats 900000 in
-- The original injection stays injective after flat tensor extension.
private theorem flatNodeBranchInclusion_injective [Module.Flat (CoordinateRing K) T] :
    Function.Injective (i K T) := by
  let A := CoordinateRing K
  let E := BranchProduct K
  let g := Algebra.linearMap A E
  let e := Algebra.TensorProduct.rid A A T
  have hInj : Function.Injective g := branchInclusion_injective K
  have hT := Module.Flat.lTensor_preserves_injective_linearMap (M := T) g hInj
  rw [← Algebra.TensorProduct.linearMap_comp_rid (B := E) A T] at hT
  intro x y hxy
  apply e.symm.injective
  apply hT
  change i K T (e (e.symm x)) = i K T (e (e.symm y))
  simpa only [e.apply_symm_apply] using hxy

set_option maxHeartbeats 1550000 in
-- Equal evaluation on both actual branch origins is exactly the image of the original chart ring.
/-- The actual node chart ring is the pullback of the true normalized
branch ring and its original node residue algebra over the pair of
its true branch residue algebras. -/
theorem actualFlatNodeConductor_isRingPullback [Module.Flat (CoordinateRing K) T] :
    IsPullback (CommRingCat.ofHom (i K T)) (CommRingCat.ofHom (o K T))
      (CommRingCat.ofHom (pair K T)) (CommRingCat.ofHom (diagonal K T)) := by
  let F := l K T
  let G := r K T
  have hSquare : CommRingCat.ofHom (i K T) ≫ CommRingCat.ofHom (pair K T) =
      CommRingCat.ofHom (o K T) ≫ CommRingCat.ofHom (diagonal K T) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (F (i K T a), G (i K T a)) = (o K T a, o K T a)
    exact Prod.ext (F.commutes a) (G.commutes a)
  refine ⟨⟨hSquare⟩, ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  have hb (x : s.pt) : (F (s.fst x), G (s.fst x)) = (s.snd x, s.snd x) :=
    ConcreteCategory.congr_hom s.condition x
  have hPoint (x : s.pt) : ∃ t : T, i K T t = s.fst x := by
    apply (actualFlatNodeNormalization_residueDifference_exact K T (s.fst x)).mp
    change F (s.fst x) - G (s.fst x) = 0
    exact sub_eq_zero.mpr ((congrArg Prod.fst (hb x)).trans (congrArg Prod.snd (hb x)).symm)
  choose a ha using hPoint
  have hi := flatNodeBranchInclusion_injective K T
  let A : s.pt →+* T := {
    toFun := a
    map_zero' := hi (by rw [ha, map_zero, map_zero])
    map_one' := hi (by rw [ha, map_one, map_one])
    map_add' := fun x y ↦ hi (by rw [ha, map_add, map_add, ha, ha])
    map_mul' := fun x y ↦ hi (by rw [ha, map_mul, map_mul, ha, ha]) }
  refine ⟨CommRingCat.ofHom A, ?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact ha x
  · apply ConcreteCategory.hom_ext
    intro x
    change o K T (a x) = s.snd x
    rw [← F.commutes, ha]
    exact congrArg Prod.fst (hb x)
  · intro m hm _
    apply ConcreteCategory.hom_ext
    intro x
    exact hi ((ConcreteCategory.congr_hom hm x).trans (ha x).symm)

end WP.AlgebraicGeometry.MarkedCurves

import Papers.WP.Proof.AlgebraicGeometry.AffineCechInvariantKernelBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineLineUnitCocycle
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-! A faithfully flat refinement of the actual affine cover preserves the
invariants of its original normalized line unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T]
  [Algebra A B] [Algebra B T] [Algebra A T] [IsScalarTower A B T]

private abbrev f := IsScalarTower.toAlgHom A B T
private abbrev liftPair : B ⊗[A] B →ₐ[A] T ⊗[A] T :=
  Algebra.TensorProduct.map (f (A := A) (B := B) (T := T)) (f (A := A) (B := B) (T := T))

private abbrev toLeft (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft (R := R) (S := R)
private abbrev toRight (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight (R := R)

private def sameFibrePair : T ⊗[A] T →ₐ[A] T ⊗[B] T :=
  Algebra.TensorProduct.lift ((toLeft B T).restrictScalars A) ((toRight B T).restrictScalars A)
    fun _ _ => Commute.all _ _

private theorem sameFibrePair_comp_liftPair (v : B ⊗[A] B) :
    sameFibrePair (A := A) (B := B) (T := T) (liftPair v) =
      algebraMap B (T ⊗[B] T) (affineLineCechDiagonal v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    simp [sameFibrePair, affineLineCechDiagonal, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.algebraMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem invariantDifference_liftPair (u : (B ⊗[A] B)ˣ) (x : B) :
    liftPair (A := A) (B := B) (T := T) (affineCechInvariantDifference u x) =
      affineCechInvariantDifference (Units.map (liftPair (A := A) (B := B) (T := T)).toMonoidHom u)
        (f (A := A) (B := B) (T := T) x) := by
  simp [affineCechInvariantDifference_apply, Algebra.TensorProduct.map_tmul]

/-- Under a faithfully flat refinement, the exact ordinary invariants of
the original unit are the invariants of its pullback. -/
def affineCechInvariantKernel_coverRefinement [Module.FaithfullyFlat B T] [Module.Flat A B]
    (u : (B ⊗[A] B)ˣ) (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1) :
    LinearMap.ker (affineCechInvariantDifference u) ≃ₗ[A]
      LinearMap.ker (affineCechInvariantDifference (Units.map (liftPair (A := A) (B := B) (T := T)).toMonoidHom u)) := by
  let φ : B →ₐ[A] T := f
  let ψ : B ⊗[A] B →ₐ[A] T ⊗[A] T := liftPair
  let u' := Units.map ψ.toMonoidHom u
  let q := sameFibrePair (A := A) (B := B) (T := T)
  let k : LinearMap.ker (affineCechInvariantDifference u) →ₗ[A]
      LinearMap.ker (affineCechInvariantDifference u') :=
    (φ.toLinearMap.comp (affineCechInvariantDifference u).ker.subtype).codRestrict
      (affineCechInvariantDifference u').ker fun x => by
        change affineCechInvariantDifference u' (φ x) = 0
        rw [← invariantDifference_liftPair, LinearMap.mem_ker.mp x.property, map_zero]
  have hf : Function.Injective φ := FaithfulSMul.algebraMap_injective B T
  let : Module.Flat A T := Module.Flat.trans A B T
  have hψ : Function.Injective ψ := TensorProduct.map_injective_of_flat_flat φ.toLinearMap φ.toLinearMap hf hf
  have hq : q (u' : T ⊗[A] T) = 1 := by
    change q (ψ (u : B ⊗[A] B)) = 1
    rw [sameFibrePair_comp_liftPair, hdiag, map_one]
  refine LinearEquiv.ofBijective k ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)), ?_⟩
  intro y
  have hy : toLeft A T (y : T) * (u' : T ⊗[A] T) = toRight A T (y : T) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp y.property)
  have hy' := congrArg q hy
  have hLeft (v : T) : q (toLeft A T v) = toLeft B T v := by simp [q, sameFibrePair]
  have hRight (v : T) : q (toRight A T v) = toRight B T v := by simp [q, sameFibrePair]
  rw [map_mul, hq, mul_one, hLeft, hRight] at hy'
  have hyEff := Algebra.IsEffective.of_faithfullyFlat B T
  obtain ⟨x, hx⟩ := (hyEff (y : T)).mp (sub_eq_zero.mpr hy')
  have hx0 : affineCechInvariantDifference u x = 0 := by
    apply hψ
    rw [map_zero, invariantDifference_liftPair]
    change affineCechInvariantDifference u' (algebraMap B T x) = 0
    rw [show algebraMap B T x = y from hx]
    exact LinearMap.mem_ker.mp y.property
  exact ⟨⟨x, LinearMap.mem_ker.mpr hx0⟩, Subtype.ext hx⟩

end WP.AlgebraicGeometry

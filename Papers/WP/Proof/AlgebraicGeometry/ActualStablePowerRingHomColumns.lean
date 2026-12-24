import Papers.WP.Proof.AlgebraicGeometry.ActualPowerRingHomImageTests
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedMatrixRecords
import Papers.WP.Proof.AlgebraicGeometry.ActualSpecAlgebraPointsNaturality

/-! Read actual marked columns before equipping the test ring with its ground algebra. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R D T : Type} [CommRing R] [CommRing D] [Algebra R D]
    [CommRing T] [Algebra R T] {g n r s : ℕ}
    (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "t" => Spec.algebraMap R D
local notation "l" => Spec.algebraMap R T
local notation "Y" => cartesianStableFamily H t

variable (φ : D →ₐ[R] T)

local notation "bb" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "ee" => cartesianStableFamilyDirectToIterated H t bb l (actualSpecMap_algHom_over φ)
local notation "FT" => cartesianStableFamily F l
local notation "HT" => cartesianStableFamily H l

@[elab_without_expected_type]
private theorem columnOnFamilies {D T : Type} [CommRing D] [CommRing T]
    (A : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (B C : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (k : D →+* T)
    (j : B ≅ cartesianStableFamily A (Spec.map (CommRingCat.ofHom k)))
    (a : C ≅ B)
    {R : Type} [CommRing R] (U V : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (p : ringOf U →+* ringOf A) (q : ringOf U →+* ringOf B) (q' : ringOf V →+* ringOf C)
    (v : Fin s → ringOf U) (u : Fin r → ringOf V)
    (M : Matrix (Fin s) (Fin r) D) (W : Matrix (Fin s) (Fin r) T)
    (hd : ∀ m i, k (M m i) = W m i)
    (hy : ∀ z : ringOf U, pull A (Spec.map (CommRingCat.ofHom k)) (p z) = forward j (q z))
    (hx : ∀ i, forward a (q' (u i)) = ∑ m, algebraMap T (ringOf B) (W m i) * q (v m))
    (i : Fin r) :
    pull A (Spec.map (CommRingCat.ofHom k)) (∑ m, M m i • p (v m)) =
      ((forward (a ≪≫ j)).comp q') (u i) := by
  rw [RingHom.comp_apply, ← forward_comp a j, RingHom.comp_apply, hx, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [Algebra.smul_def, map_mul, map_mul, pull_algebraMap A k (M m i),
    forward_commutes j (W m i), hd m i, hy (v m)]

@[elab_without_expected_type]
private theorem reverseColumnOnFamilies {D T : Type} [CommRing D] [CommRing T]
    (A : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (B C : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (k : D →+* T)
    (j : B ≅ cartesianStableFamily A (Spec.map (CommRingCat.ofHom k)))
    (a : C ≅ B)
    {R : Type} [CommRing R] (U V : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (p : ringOf U →+* ringOf A) (q : ringOf U →+* ringOf B) (q' : ringOf V →+* ringOf C)
    (v : Fin s → ringOf U) (u : Fin r → ringOf V)
    (M : Matrix (Fin r) (Fin s) D) (W : Matrix (Fin r) (Fin s) T)
    (hd : ∀ m i, k (M m i) = W m i)
    (hy : ∀ z : ringOf U, pull A (Spec.map (CommRingCat.ofHom k)) (p z) = forward j (q z))
    (hx : ∀ m, forward a.symm (q (v m)) = ∑ i, algebraMap T (ringOf C) (W i m) * q' (u i))
    (z : Fin r → ringOf A)
    (hz : ∀ i, pull A (Spec.map (CommRingCat.ofHom k)) (z i) =
      ((forward (a ≪≫ j)).comp q') (u i)) (m : Fin s) :
    pull A (Spec.map (CommRingCat.ofHom k)) (∑ i, M i m • z i) =
      pull A (Spec.map (CommRingCat.ofHom k)) (p (v m)) := by
  have hrev : forward j (q (v m)) = forward (a ≪≫ j) (forward a.symm (q (v m))) := by
    conv_rhs => rw [← RingHom.comp_apply, forward_comp, Iso.symm_self_id_assoc]
  rw [hy (v m), hrev, hx m, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Algebra.smul_def, map_mul, map_mul, pull_algebraMap A k (M i m),
    forward_commutes (a ≪≫ j) (W i m), hd i m, hz i, RingHom.comp_apply]

/-- The transported column has the same value as the original marked pullback
of its generator on the actual iterated Cartesian test. -/
theorem actualStablePowerRingHomColumn (a : FT ≅ HT) (u : Fin r → ringOf F)
    (v : Fin s → ringOf H) (M : Matrix (Fin s) (Fin r) D)
    (h : actualMarkedMatrixRecords F H u v a (M.map φ))
    (hOriginal : ∀ x : ringOf H,
      pull Y bb (pull H t x) = forward ee (pull H l x)) (i : Fin r) :
    pull Y bb (∑ j, M j i • pull H t (v j)) =
      ((forward (a ≪≫ ee)).comp (pull F l)) (u i) := by
  exact columnOnFamilies Y HT FT φ.toRingHom ee a H F (pull H t) (pull H l) (pull F l)
    v u M (M.map φ) (fun _ _ ↦ rfl) hOriginal h i

/-- The reverse column recovers the original target generator on the same
Cartesian test where the forward generator values are prescribed. -/
theorem actualStablePowerRingHomReverseColumn (a : FT ≅ HT)
    (u : Fin r → ringOf F) (v : Fin s → ringOf H) (N : Matrix (Fin r) (Fin s) D)
    (h : actualMarkedMatrixRecords H F v u a.symm (N.map φ))
    (hOriginal : ∀ x : ringOf H,
      pull Y bb (pull H t x) = forward ee (pull H l x))
    (z : Fin r → ringOf Y)
    (hz : ∀ i, pull Y bb (z i) = ((forward (a ≪≫ ee)).comp (pull F l)) (u i))
    (j : Fin s) :
    pull Y bb (∑ i, N i j • z i) = pull Y bb (pull H t (v j)) := by
  exact reverseColumnOnFamilies Y HT FT φ.toRingHom ee a H F (pull H t) (pull H l) (pull F l)
    v u N (N.map φ) (fun _ _ ↦ rfl) hOriginal h z hz j

end WP.AlgebraicGeometry.MarkedCurves

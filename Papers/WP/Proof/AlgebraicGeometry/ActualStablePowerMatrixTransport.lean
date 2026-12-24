import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerRingHomColumns
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerTestJointDetection

/-! Transport of an entire homogeneous piece through the two tested matrices. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

section Linear

variable {R D B : Type} [CommRing R] [CommRing D] [Algebra R D]
    [CommRing B] [Algebra D B] {r s : ℕ}

@[elab_without_expected_type]
private theorem imageFromColumns {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (U : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (P : Submodule R (ringOf F)) (Q : Submodule D (ringOf U))
    (u : Fin r → ringOf F) {V : Type} [CommRing V] (v : Fin s → V) (p : V →+* ringOf U)
    (M : Matrix (Fin s) (Fin r) D)
    (hu : Submodule.span R (Set.range u) = P)
    (hv : Submodule.span D (Set.range fun j => p (v j)) = Q) :
    ∃ b : P → Q, ∀ (L : Type) [CommRing L] (f : ringOf F →+* L) (g : ringOf U →+* L),
      (∀ a, f (algebraMap R (ringOf F) a) = g (algebraMap D (ringOf U) (algebraMap R D a))) →
      (∀ i, g (∑ j, M j i • p (v j)) = f (u i)) →
      ∀ y (hy : y ∈ P), g (b ⟨y, hy⟩).val = f y := by
  have hrep (x : P) : ∃ c : Fin r → R, (∑ i, c i • u i) = x.val := by
    apply (Submodule.mem_span_range_iff_exists_fun R (v := u)).mp
    rw [hu]
    exact x.property
  choose c hc using hrep
  have hv' (j : Fin s) : p (v j) ∈ Q := by
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self j)
  have him (x : P) : (∑ i, algebraMap R D (c x i) • (∑ j, M j i • p (v j))) ∈ Q :=
    Q.sum_mem fun i _ => Q.smul_mem _ (Q.sum_mem fun j _ => Q.smul_mem _ (hv' j))
  refine ⟨fun x => ⟨_, him x⟩, ?_⟩
  intro L _ f g hf he y hy
  let x : P := ⟨y, hy⟩
  change g (∑ i, algebraMap R D (c x i) • (∑ j, M j i • p (v j))) = f x.val
  rw [← hc x, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hf, he i]

@[elab_without_expected_type]
private theorem spanFromReverse (Q : Submodule D B) (v : Fin s → B)
    (hv : Submodule.span D (Set.range v) = Q) (z : Fin r → Q)
    (N : Matrix (Fin r) (Fin s) D)
    (hrev : ∀ j, (∑ i, N i j • (z i).val) = v j) :
    Submodule.span D (Set.range fun i => (z i).val) = Q := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (z i).property
  · conv_lhs => rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [← hrev j]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end Linear

variable {R D T : Type} [CommRing R] [CommRing D] [Algebra R D]
    [CommRing T] [Algebra R T] {g n r s d : ℕ}
    (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase
local notation "t" => Spec.algebraMap R D
local notation "l" => Spec.algebraMap R T
local notation "Y" => cartesianStableFamily H t

/-- The degree as a submodule of the original section ring. -/
abbrev actualStablePowerPiece (d : ℕ) : Submodule R (ringOf F) :=
  grade F (frames F) d

section Test

variable (φ : D →ₐ[R] T)

local notation "bb" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "ee" => cartesianStableFamilyDirectToIterated H t bb l (actualSpecMap_algHom_over φ)
local notation "FT" => cartesianStableFamily F l
local notation "HT" => cartesianStableFamily H l

private theorem testComposition :
    (pull Y bb).comp (pull H t) = (forward ee).comp (pull H l) := by
  let : Algebra D T := φ.toRingHom.toAlgebra
  let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  exact pull_comp (S := D) (T := T) H (actualSpecMap_algHom_over φ)

private theorem testOriginal (x : ringOf H) :
    pull Y bb (pull H t x) = forward ee (pull H l x) := by
  have h := RingHom.congr_fun (testComposition H φ) x
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact h

-- Move along the actual base arrow before constructing its pullback family.
private theorem scalarAlong (f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap R T))) (r : R) :
    pull F f (algebraMap R (ringOf F) r) =
      algebraMap T (ringOf (cartesianStableFamily F f)) (algebraMap R T r) := by
  subst f
  exact pull_algebraMap F (algebraMap R T) r

private theorem scalarBase (r : R) :
    pull F l (algebraMap R (ringOf F) r) = algebraMap T (ringOf FT) (algebraMap R T r) :=
  scalarAlong F l rfl r

@[elab_without_expected_type]
private theorem scalarCompatibility
    (U : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (a : FT ≅ cartesianStableFamily U bb) (r : R) :
    ((forward a).comp (pull F l)) (algebraMap R (ringOf F) r) =
      pull U bb (algebraMap D (ringOf U) (algebraMap R D r)) := by
  have he : algebraMap R T r = φ.toRingHom (algebraMap R D r) := (φ.commutes r).symm
  rw [RingHom.comp_apply, scalarBase F, forward_commutes,
    pull_algebraMap U φ.toRingHom, he]

private theorem testScalars (a : FT ≅ HT) (r : R) :
    ((forward (a ≪≫ ee)).comp (pull F l)) (algebraMap R (ringOf F) r) =
      pull Y bb (algebraMap D (ringOf Y) (algebraMap R D r)) := by
  exact scalarCompatibility F φ Y (a ≪≫ ee) r

/-- The image of every section specializes to the section read from the actual marked
isomorphism, using the canonical comparison to the iterated Cartesian pullback. -/
def actualStablePowerImageRecords (a : FT ≅ HT)
    (b : actualStablePowerPiece F d → actualStablePowerPiece Y d) : Prop :=
  ∀ y (hy : y ∈ actualStablePowerPiece F d),
    pull Y bb (b ⟨y, hy⟩).val = ((forward (a ≪≫ ee)).comp (pull F l)) y

end Test

variable (X : ∀ (T : Type) [CommRing T] [Algebra R T], Type w)
    (ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (D →ₐ[R] T))
    (a : ∀ (T : Type) [CommRing T] [Algebra R T], X T →
      (cartesianStableFamily F (Spec.algebraMap R T) ≅
        cartesianStableFamily H (Spec.algebraMap R T)))

/-- A recorded rectangular matrix lifts the pointwise action to an entire degree over
the parameter algebra. No choice of compatible bases or flatness is required. -/
theorem exists_actualStablePowerImageRecords
    (u : Fin r → ringOf F) (v : Fin s → ringOf H)
    (E : Matrix (Fin r) (Fin r) R) (J : Matrix (Fin s) (Fin s) R)
    (hu : ActualStablePowerIdempotent F d r u E) (hv : ActualStablePowerIdempotent H d s v J)
    (M : Matrix (Fin s) (Fin r) D)
    (hM : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualMarkedMatrixRecords F H u v (a T x) (M.map (ρ T x))) :
    ∃ b : actualStablePowerPiece F d → actualStablePowerPiece Y d,
      ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
        actualStablePowerImageRecords F H (ρ T x) (a T x) b := by
  obtain ⟨b, hb⟩ := imageFromColumns F Y
    (actualStablePowerPiece F d) (actualStablePowerPiece Y d)
    u v (pull H t) M hu.2.2.1 (hv.2.2.2 D).1
  refine ⟨b, ?_⟩
  intro T _ _ x
  have hstep := actualStablePowerRingHomColumn F H (ρ T x) (a T x) u v M
    (hM T x) (testOriginal H (ρ T x))
  exact hb _ _ _ (testScalars F H (ρ T x) (a T x)) hstep

@[elab_without_expected_type]
private theorem spanOnTests
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (v : Fin s → ringOf H) (p : ringOf H →+* ringOf G)
    (z : Fin r → ringOf G) (hz : ∀ i, z i ∈ actualStablePowerPiece G d)
    (N : Matrix (Fin r) (Fin s) D)
    (hv : Submodule.span D (Set.range fun j => p (v j)) = actualStablePowerPiece G d)
    (hdet : ∀ y ∈ grade G (frames G) d,
      (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
        pull G (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom)) y = 0) → y = 0)
    (hrev : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T) (j : Fin s),
      pull G (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom)) (∑ i, N i j • z i) =
        pull G (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom)) (p (v j))) :
    Submodule.span D (Set.range z) = actualStablePowerPiece G d := by
  apply spanFromReverse (B := ringOf G) _ _ hv (fun i => ⟨z i, hz i⟩) N
  intro j
  apply sub_eq_zero.mp
  refine hdet _ ((actualStablePowerPiece G d).sub_mem ?_ ?_) ?_
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hz i)
  · rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self j)
  · intro T _ _ x
    rw [map_sub, hrev T x j, sub_self]

/-- A recorded inverse matrix forces the images of the original generators to span the
target degree over the parameter algebra. Tests need only detect scalars jointly. -/
theorem actualStablePowerImageRecords_span {m : ℕ}
    (hH : ActualStablePowerPresentations H m) (hd : m ≤ d)
    (hj : ∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0)
    (u : Fin r → ringOf F) (v : Fin s → ringOf H)
    (E : Matrix (Fin r) (Fin r) R) (J : Matrix (Fin s) (Fin s) R)
    (hu : ActualStablePowerIdempotent F d r u E) (hv : ActualStablePowerIdempotent H d s v J)
    (N : Matrix (Fin r) (Fin s) D)
    (hN : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualMarkedMatrixRecords H F v u (a T x).symm (N.map (ρ T x)))
    (b : actualStablePowerPiece F d → actualStablePowerPiece Y d)
    (hb : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualStablePowerImageRecords F H (ρ T x) (a T x) b) :
    Submodule.span D (Set.range fun i => (b ⟨u i, hu.2.1 i⟩).val) =
      actualStablePowerPiece Y d := by
  have hdet := exists_actualStablePowerTest_uniformJointDetection_of_presentations
    H m hH d hd D X ρ hj
  refine spanOnTests H X ρ Y v (pull H t) (fun i => (b ⟨u i, hu.2.1 i⟩).val)
    (fun i => (b ⟨u i, hu.2.1 i⟩).property) N
    (hv.2.2.2 D).1 hdet ?_
  intro T _ _ x
  exact actualStablePowerRingHomReverseColumn F H (ρ T x) (a T x) u v N (hN T x)
    (testOriginal H (ρ T x)) (fun i => (b ⟨u i, hu.2.1 i⟩).val)
    (fun i => hb T x (u i) (hu.2.1 i))

end WP.AlgebraicGeometry.MarkedCurves

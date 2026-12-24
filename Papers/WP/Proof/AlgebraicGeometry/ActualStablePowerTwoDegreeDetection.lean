import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerMatrixTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerTransportIdentities
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedPowerScalarPullback

/-! Marked matrix comparisons in two degrees detect all transported identities. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R D T : Type} [CommRing R] [CommRing D] [Algebra R D]
    [CommRing T] [Algebra R T] {g n d m : ℕ}
    (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "t" => Spec.algebraMap R D
local notation "l" => Spec.algebraMap R T
local notation "Y" => cartesianStableFamily H t

section Test

variable (φ : D →ₐ[R] T)

local notation "bb" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "ee" => cartesianStableFamilyDirectToIterated H t bb l (actualSpecMap_algHom_over φ)
local notation "FT" => cartesianStableFamily F l
local notation "HT" => cartesianStableFamily H l

private theorem markedAlong (f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (U : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (a : cartesianStableFamily F f ≅ U) (r : R) :
    ((forward a).comp (pull F f)) (algebraMap R (ringOf F) r) =
      algebraMap T (ringOf U) (algebraMap R T r) := by
  subst f
  rw [RingHom.comp_apply]
  exact actualStableMarkedPowerPullback_algebraMap F (algebraMap R T) a r

@[elab_without_expected_type]
private theorem compareScalar (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (a : FT ≅ cartesianStableFamily G bb) (r : R) :
    ((forward a).comp (pull F l)) (algebraMap R (ringOf F) r) =
      pull G bb (algebraMap D (ringOf G) (algebraMap R D r)) := by
  have he : algebraMap R T r = φ.toRingHom (algebraMap R D r) := (φ.commutes r).symm
  rw [markedAlong F l rfl _ a r, pull_algebraMap G φ.toRingHom, he]

end Test

@[elab_without_expected_type]
private theorem identityAtPair
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    [Algebra R (ringOf G)] [IsScalarTower R D (ringOf G)]
    (P P' : Submodule R (ringOf F)) (Q Q' : Submodule D (ringOf G))
    (v : P → Q) (w : P' → Q') (z : ringOf G)
    (test : ∀ (L : Type) [CommRing L] [Algebra R L]
      (f : ringOf F →ₐ[R] L) (g : ringOf G →ₐ[R] L),
      (∀ x, g (v x).val = f x.val) → (∀ x, g (w x).val = f x.val) → g z = 0)
    (L : Type) [CommRing L] (f : ringOf F →+* L) (g : ringOf G →+* L)
    (hs : ∀ a, f (algebraMap R (ringOf F) a) =
      g (algebraMap D (ringOf G) (algebraMap R D a)))
    (hv : ∀ x (hx : x ∈ P), g (v ⟨x, hx⟩).val = f x)
    (hw : ∀ x (hx : x ∈ P'), g (w ⟨x, hx⟩).val = f x) :
    g z = 0 := by
  let σ := f.comp (algebraMap R (ringOf F))
  have hg (a : R) : g (algebraMap R (ringOf G) a) = σ a := by
    rw [IsScalarTower.algebraMap_apply R D (ringOf G)]
    exact (hs a).symm
  let : Algebra R L := σ.toAlgebra
  let f' : ringOf F →ₐ[R] L := { __ := f, commutes' := fun _ => rfl }
  let g' : ringOf G →ₐ[R] L := { __ := g, commutes' := hg }
  exact test L f' g' (fun x => hv x.val x.property) (fun x => hw x.val x.property)

variable (X : ∀ (T : Type) [CommRing T] [Algebra R T], Type w)
    (ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (D →ₐ[R] T))
    (a : ∀ (T : Type) [CommRing T] [Algebra R T], X T →
      (cartesianStableFamily F (Spec.algebraMap R T) ≅
        cartesianStableFamily H (Spec.algebraMap R T)))

/-- Images recorded on the very same marked tests in two degrees satisfy the
detection criterion for the homogeneous relations and the covering identities. -/
theorem actualStablePowerTestsDetect_of_imageRecords
    [Algebra R (ringOf Y)] [IsScalarTower R D (ringOf Y)] {k : ℕ}
    (hH : ActualStablePowerPresentations H k) (hd : k ≤ d)
    (hj : ∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0)
    (v : actualStablePowerPiece F d → actualStablePowerPiece Y d)
    (w : actualStablePowerPiece F (m • d) → actualStablePowerPiece Y (m • d))
    (hv : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualStablePowerImageRecords F H (ρ T x) (a T x) v)
    (hw : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualStablePowerImageRecords F H (ρ T x) (a T x) w) :
    actualPowerTestsDetect (A := ringOf F) (B := ringOf Y)
      (G := actualStablePowerPiece F) (H := actualStablePowerPiece Y) v w := by
  intro e he z hz test
  refine exists_actualStablePowerTest_uniformJointDetection_of_presentations
    H k hH e (hd.trans he) D X ρ hj z hz ?_
  intro T _ _ x
  have scalar := compareScalar F (ρ T x) Y (a T x ≪≫
    cartesianStableFamilyDirectToIterated H t
      (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom)) (Spec.algebraMap R T)
      (actualSpecMap_algHom_over (ρ T x)))
  exact identityAtPair F Y _ _ _ _ v w z test _ _ _ scalar (hv T x) (hw T x)

/-- A forward and reverse matrix in the generating degree, together with just a
forward matrix in the auxiliary degree, suffice for the two component comparisons.
The returned image spans the entire target degree, including over nonreduced bases. -/
theorem exists_actualStablePowerTestsDetect_of_matrices
    [Algebra R (ringOf Y)] [IsScalarTower R D (ringOf Y)] {k r s r' s' : ℕ}
    (hH : ActualStablePowerPresentations H k) (hd : k ≤ d)
    (hj : ∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0)
    (u : Fin r → ringOf F) (q : Fin s → ringOf H)
    (E : Matrix (Fin r) (Fin r) R) (J : Matrix (Fin s) (Fin s) R)
    (hu : ActualStablePowerIdempotent F d r u E) (hq : ActualStablePowerIdempotent H d s q J)
    (M : Matrix (Fin s) (Fin r) D) (N : Matrix (Fin r) (Fin s) D)
    (hM : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualMarkedMatrixRecords F H u q (a T x) (M.map (ρ T x)))
    (hN : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualMarkedMatrixRecords H F q u (a T x).symm (N.map (ρ T x)))
    (u' : Fin r' → ringOf F) (q' : Fin s' → ringOf H)
    (E' : Matrix (Fin r') (Fin r') R) (J' : Matrix (Fin s') (Fin s') R)
    (hu' : ActualStablePowerIdempotent F (m • d) r' u' E')
    (hq' : ActualStablePowerIdempotent H (m • d) s' q' J')
    (M' : Matrix (Fin s') (Fin r') D)
    (hM' : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      actualMarkedMatrixRecords F H u' q' (a T x) (M'.map (ρ T x))) :
    ∃ (v : actualStablePowerPiece F d → actualStablePowerPiece Y d)
        (w : actualStablePowerPiece F (m • d) → actualStablePowerPiece Y (m • d)),
      actualPowerTestsDetect (A := ringOf F) (B := ringOf Y)
        (G := actualStablePowerPiece F) (H := actualStablePowerPiece Y) v w ∧
      Submodule.span D (Set.range fun i => (v ⟨u i, hu.2.1 i⟩).val) =
        actualStablePowerPiece Y d ∧
      (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
        actualStablePowerImageRecords F H (ρ T x) (a T x) v) ∧
      (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
        actualStablePowerImageRecords F H (ρ T x) (a T x) w) := by
  obtain ⟨v, hv⟩ := exists_actualStablePowerImageRecords F H X ρ a u q E J hu hq M hM
  obtain ⟨w, hw⟩ :=
    exists_actualStablePowerImageRecords F H X ρ a u' q' E' J' hu' hq' M' hM'
  exact ⟨v, w, actualStablePowerTestsDetect_of_imageRecords F H X ρ a hH hd hj v w hv hw,
    actualStablePowerImageRecords_span F H X ρ a hH hd hj u q E J hu hq N hN v hv, hv, hw⟩

end WP.AlgebraicGeometry.MarkedCurves

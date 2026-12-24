import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerNormalizedMatrix
import Papers.WP.Proof.AlgebraicGeometry.ActualPowerParameterImage
import Mathlib.RingTheory.FiniteType

/-! The finite-type parameter algebra read from two pairs of normalized matrices. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev Vars (r s : ℕ) := (Fin s × Fin r) ⊕ (Fin r × Fin s)

variable {R D T : Type} [CommRing R] [CommRing D] [CommRing T]
    [Algebra R D] [Algebra R T] {g n d : ℕ}
    (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "l" => Spec.algebraMap R D
local notation "t" => Spec.algebraMap R T
local notation "FD" => cartesianStableFamily F l
local notation "HD" => cartesianStableFamily H l
local notation "FT" => cartesianStableFamily F t
local notation "HT" => cartesianStableFamily H t

variable (u : ActualStablePowerColumns F d) (v : ActualStablePowerColumns H d)

private def readMatrices (a : FT ≅ HT) : MvPolynomial (Vars u.count v.count) R →ₐ[R] T :=
  aeval (Sum.elim (fun p => actualStablePowerNormalizedMatrix F H u v a p.1 p.2)
    (fun p => actualStablePowerNormalizedMatrix H F v u a.symm p.1 p.2))

variable (φ : D →ₐ[R] T)

local notation "bb" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "ef" => cartesianStableFamilyDirectToIterated F l bb t (actualSpecMap_algHom_over φ)
local notation "eh" => cartesianStableFamilyDirectToIterated H l bb t (actualSpecMap_algHom_over φ)

private theorem reverseSquare {V : Type*} [Category* V] {A B C D : V}
    (i : A ≅ C) (j : B ≅ D) (a : C ≅ D) (b : A ≅ B)
    (h : b ≪≫ j = i ≪≫ a) : b.symm ≪≫ i = j ≪≫ a.symm := by
  have he := congrArg (fun z => b.symm ≪≫ z ≪≫ a.symm) h
  simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id, Iso.trans_refl]
    using he.symm

private theorem readMatrices_map (a : FD ≅ HD) (b : FT ≅ HT)
    (hc : b ≪≫ eh = ef ≪≫ (cartesianStableFamilyFunctor bb).mapIso a) :
    readMatrices F H u v b = φ.comp (readMatrices F H u v a) := by
  have hi : b.symm ≪≫ ef = eh ≪≫ (cartesianStableFamilyFunctor bb).mapIso a.symm := by
    rw [Functor.mapIso_symm]
    exact reverseSquare _ _ _ _ hc
  apply MvPolynomial.algHom_ext
  rintro (⟨i, j⟩ | ⟨i, j⟩)
  · simp only [readMatrices, aeval_X, Sum.elim_inl, AlgHom.comp_apply]
    exact congrArg (fun M => M i j) (actualStablePowerNormalizedMatrix_map F H φ u v a b hc)
  · simp only [readMatrices, aeval_X, Sum.elim_inr, AlgHom.comp_apply]
    exact congrArg (fun M => M i j)
      (actualStablePowerNormalizedMatrix_map H F φ v u a.symm b.symm hi)

variable (X : ∀ (T : Type) [CommRing T] [Algebra R T], Type w)
    (a : ∀ (T : Type) [CommRing T] [Algebra R T], X T →
      (cartesianStableFamily F (Spec.algebraMap R T) ≅
        cartesianStableFamily H (Spec.algebraMap R T)))

private theorem readMatrices_pair
    (ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (D →ₐ[R] T))
    (p : MvPolynomial (Vars u.count v.count) R →ₐ[R] D)
    (hp : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      (ρ T x).comp p = readMatrices F H u v (a T x)) :
    ActualStablePowerMatrixPair F H X ρ a u v := by
  let M : Matrix (Fin v.count) (Fin u.count) D :=
    Matrix.of fun i j => p (MvPolynomial.X (Sum.inl (i, j)))
  let N : Matrix (Fin u.count) (Fin v.count) D :=
    Matrix.of fun i j => p (MvPolynomial.X (Sum.inr (i, j)))
  refine ⟨M, N, ?_, ?_⟩
  · intro T _ _ x
    have he : M.map (ρ T x) = actualStablePowerNormalizedMatrix F H u v (a T x) := by
      ext i j
      change ((ρ T x).comp p) (MvPolynomial.X (Sum.inl (i, j))) = _
      rw [hp T x, readMatrices, aeval_X]
      rfl
    rw [he]
    exact actualStablePowerNormalizedMatrix_records F H u v (a T x)
  · intro T _ _ x
    have he : N.map (ρ T x) = actualStablePowerNormalizedMatrix H F v u (a T x).symm := by
      ext i j
      change ((ρ T x).comp p) (MvPolynomial.X (Sum.inr (i, j))) = _
      rw [hp T x, readMatrices, aeval_X]
      rfl
    rw [he]
    exact actualStablePowerNormalizedMatrix_records H F v u (a T x).symm

/-- The coordinate assignments commute with every scalar arrow for which the
two original marked paths agree after Cartesian comparison. -/
def ActualStablePowerScalarNatural
    (ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (D →ₐ[R] T)) : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x : X A) (y : X B),
    let c := Spec.algebraMap R A
    let e := Spec.algebraMap R B
    let k := Spec.map (CommRingCat.ofHom f.toRingHom)
    a B y ≪≫ cartesianStableFamilyDirectToIterated H c k e (actualSpecMap_algHom_over f) =
      cartesianStableFamilyDirectToIterated F c k e (actualSpecMap_algHom_over f) ≪≫
        (cartesianStableFamilyFunctor k).mapIso (a A x) →
    ρ B y = f.comp (ρ A x)

private theorem parameterPairs {e : ℕ}
    (u' : ActualStablePowerColumns F e) (v' : ActualStablePowerColumns H e) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A),
      Algebra.FiniteType R A ∧
      ∃ ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (A →ₐ[R] T),
        ActualStablePowerScalarNatural F H X a ρ ∧
        (∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0) ∧
        ActualStablePowerMatrixPair F H X ρ a u v ∧
        ActualStablePowerMatrixPair F H X ρ a u' v' := by
  let b := fun (T : Type) [CommRing T] [Algebra R T] (x : X T) =>
    readMatrices F H u v (a T x)
  let c := fun (T : Type) [CommRing T] [Algebra R T] (x : X T) =>
    readMatrices F H u' v' (a T x)
  obtain ⟨p, q, h⟩ := actualPowerParameterImage_projections X b c
  refine ⟨actualPowerParameterImage X b c, inferInstance, inferInstance,
    actualPowerParameterImage_finiteType X b c, actualPowerParameterImagePoint X b c,
    ?_, actualPowerParameterImage_zero X b c, ?_, ?_⟩
  · intro A B _ _ _ _ f x y _ _ _ hpath
    exact actualPowerParameterImage_natural X b c f x y
      (readMatrices_map F H u v f (a A x) (a B y) hpath)
      (readMatrices_map F H u' v' f (a A x) (a B y) hpath)
  · exact readMatrices_pair F H u v X a _ p (fun T _ _ x => (h T x).1)
  · exact readMatrices_pair F H u' v' X a _ q (fun T _ _ x => (h T x).2)

/-- A finite-type algebra and an actual relative isomorphism whose first projection
recovers every marked test. The parameter readout commutes with the marked paths. -/
theorem exists_actualStablePowerParameterReconstruction [Algebra ℂ R] {k k' : ℕ}
    (hRange : 2 < 2 * g + n) (hF : ActualStablePowerPresentations F k)
    (hH : ActualStablePowerPresentations H k') :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A),
      Algebra.FiniteType R A ∧
      ∃ ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (A →ₐ[R] T),
        ActualStablePowerScalarNatural F H X a ρ ∧
        (∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0) ∧
        let c := Spec.algebraMap R A
        ∃ i : pullback F.prestable.projection c ≅ pullback H.prestable.projection c,
          i.hom ≫ pullback.snd H.prestable.projection c = pullback.snd F.prestable.projection c ∧
          ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
            (a T x).hom.iso.hom ≫ pullback.fst H.prestable.projection (Spec.algebraMap R T) =
              markedCartesianRestriction F.prestable.projection c
                (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom)) (Spec.algebraMap R T)
                (actualSpecMap_algHom_over (ρ T x)) ≫
                i.hom ≫ pullback.fst H.prestable.projection c := by
  obtain ⟨_, _, b, c, b', c', _, _, hrec⟩ :=
    exists_actualStablePowerMatrixReconstruction.{w} F H hRange hF hH 0
  obtain ⟨A, _, _, hA, ρ, hnat, hj, he, he'⟩ := parameterPairs F H b c X a b' c'
  exact ⟨A, inferInstance, inferInstance, hA, ρ, hnat, hj, hrec A X ρ a hj he he'⟩

end WP.AlgebraicGeometry.MarkedCurves

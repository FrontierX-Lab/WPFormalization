import Papers.WP.Proof.AlgebraicGeometry.ActualLocalFieldDescent
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.Perfect

/-! For a stable curve over an actual rational base, every ground-field
fibre descends along a surjective locally finite type cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A point over a perfect field lifts to the original cover after a
finite separable field extension. -/
theorem exists_finiteSeparableField_lift_of_perfectField {S T : Scheme.{0}} (u : T ⟶ S)
    [Surjective u] [LocallyOfFiniteType u] (K : Type) [Field K] [PerfectField K]
    (y : Spec (CommRingCat.of K) ⟶ S) :
    ∃ (L : Type) (hL : Field L), letI := hL
      ∃ (alg : Algebra K L), letI := alg
        FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
        ∃ z : Spec (CommRingCat.of L) ⟶ T,
          z ≫ u = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y := by
  let F := pullback u y
  let q : F ⟶ Spec (CommRingCat.of K) := pullback.snd u y
  obtain ⟨x, _⟩ := q.surjective (IsLocalRing.closedPoint K)
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, _⟩ :=
    F.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : Scheme.{0} := @Scheme.Opens.toScheme F V
  let j : W ⟶ F := @Scheme.Opens.ι F V
  let : IsAffine W := hV
  let A : CommRingCat := Γ(W, ⊤)
  let t : Spec A ⟶ F := W.isoSpec.inv ≫ j
  let : LocallyOfFiniteType q :=
    MorphismProperty.pullback_snd u y (inferInstanceAs (LocallyOfFiniteType u))
  let : IsOpenImmersion j := by dsimp only [j]; infer_instance
  let : LocallyOfFiniteType (t ≫ q) := by dsimp only [t]; infer_instance
  obtain ⟨r, hr⟩ := Spec.map_surjective (t ≫ q)
  let : Algebra K A := r.hom.toAlgebra
  have hType : LocallyOfFiniteType (Spec.map r) :=
    hr.symm ▸ (inferInstanceAs (LocallyOfFiniteType (t ≫ q)))
  let : Algebra.FiniteType K A := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hType
  let vA : Spec A := W.isoSpec.hom ⟨x, hx⟩
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨vA⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let : M.IsMaximal := hM
  let L := A ⧸ M
  let hL : Field L := Ideal.Quotient.field M
  let : Field L := hL
  let alg : Algebra K L := inferInstance
  let : Algebra.FiniteType K L := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (inferInstance : Algebra.FiniteType A L)
  let : FiniteDimensional K L := finite_of_finite_type_of_isJacobsonRing K L
  let v : Spec (CommRingCat.of L) ⟶ F :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk M)) ≫ t
  let z : Spec (CommRingCat.of L) ⟶ T := v ≫ pullback.fst u y
  have hq : v ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk M)) ≫ t) ≫ q = _
    rw [Category.assoc, ← hr, ← Spec.map_comp]
    rfl
  refine ⟨L, hL, alg, inferInstance, inferInstance, z, ?_⟩
  change (v ≫ pullback.fst u y) ≫ u = _
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (fun k => k ≫ y) hq

/-- The actual fibre descends with its nodes, dimension and native
cohomological genus on the original perfect field. -/
theorem prestableFieldFibre_descend_of_perfectField {S T X : Scheme.{0}} {g : ℕ}
    (p : X ⟶ S) [IsProper p] (u : T ⟶ S) [Surjective u] [LocallyOfFiniteType u]
    (h : ∀ (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ T),
      PrestableFieldFibre (pullback.snd (pullback.snd p u) z) g)
    (K : Type) [Field K] [PerfectField K] (y : Spec (CommRingCat.of K) ⟶ S) :
    PrestableFieldFibre (pullback.snd p y) g := by
  obtain ⟨L, hL, alg, hDim, hSep, z, hz⟩ := exists_finiteSeparableField_lift_of_perfectField u K y
  let : Field L := hL
  let : Algebra K L := alg
  let : FiniteDimensional K L := hDim
  let : Algebra.IsSeparable K L := hSep
  let e := iteratedPullbackIso p u z
  have hq : e.inv ≫ pullback.snd (pullback.snd p u) z = pullback.snd p (z ≫ u) := by
    rw [← iteratedPullbackIso_snd p u z, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hF := prestableFieldFibre_of_iso (h L z) e.symm hq
  rw [hz] at hF
  exact prestableFieldFibre_of_finiteSeparableFieldChange p y hF

/-- All actual field-valued points of a scheme over the rational spectrum
have their original prestable fibre data descended along the cover. -/
theorem allPrestableFieldFibres_descend_over_rationals {S T X : Scheme.{0}} {g : ℕ}
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) (p : X ⟶ S) [IsProper p]
    (u : T ⟶ S) [Surjective u] [LocallyOfFiniteType u]
    (h : ∀ (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ T),
      PrestableFieldFibre (pullback.snd (pullback.snd p u) z) g)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    PrestableFieldFibre (pullback.snd p y) g := by
  obtain ⟨a, _⟩ := Spec.map_surjective (y ≫ qS)
  let : CharZero K := charZero_of_injective_ringHom a.hom.injective
  exact prestableFieldFibre_descend_of_perfectField p u h K y

end WP.AlgebraicGeometry.MarkedCurves

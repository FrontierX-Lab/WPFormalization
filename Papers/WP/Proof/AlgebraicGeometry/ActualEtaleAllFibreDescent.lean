import Papers.WP.Proof.AlgebraicGeometry.ActualLocalFieldDescent
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Descent of the original field-fibre conditions along a surjective étale cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every original field point lifts along a surjective étale morphism
after a finite separable extension of the original field. -/
theorem exists_finiteSeparableField_lift_etale {S T : Scheme.{0}} (u : T ⟶ S)
    [Surjective u] [Etale u] (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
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
  let : Etale q := MorphismProperty.pullback_snd u y (inferInstanceAs (Etale u))
  let : IsOpenImmersion j := by dsimp only [j]; infer_instance
  let : Etale (t ≫ q) := by dsimp only [t]; infer_instance
  obtain ⟨r, hr⟩ := Spec.map_surjective (t ≫ q)
  let : Algebra K A := r.hom.toAlgebra
  have hEtale : Etale (Spec.map r) := hr.symm ▸ (inferInstanceAs (Etale (t ≫ q)))
  let : Algebra.Etale K A := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hEtale
  have xA : Spec A := W.isoSpec.hom ⟨x, hx⟩
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨xA⟩
  let : Module.Finite K A := Algebra.FormallyUnramified.finite_of_free K A
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let : M.IsMaximal := hM
  let L := A ⧸ M
  let hL : Field L := Ideal.Quotient.field M
  let : Field L := hL
  let alg : Algebra K L := inferInstance
  let : FiniteDimensional K L := inferInstance
  let : Algebra.IsSeparable K L := inferInstance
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

/-- All original field fibres of a proper scheme descend from the actual
Cartesian family on a surjective étale cover. -/
theorem allPrestableFieldFibres_descend_etale {S T X : Scheme.{0}} {genus : ℕ}
    (p : X ⟶ S) [IsProper p] (u : T ⟶ S) [Surjective u] [Etale u]
    (hp : ∀ (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ T),
      PrestableFieldFibre (pullback.snd (pullback.snd p u) z) genus)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    PrestableFieldFibre (pullback.snd p y) genus := by
  obtain ⟨L, hL, alg, hd, hs, z, hz⟩ := exists_finiteSeparableField_lift_etale u K y
  let : Field L := hL
  let : Algebra K L := alg
  let : FiniteDimensional K L := hd
  let : Algebra.IsSeparable K L := hs
  let e := iteratedPullbackIso p u z
  have hq : e.inv ≫ pullback.snd (pullback.snd p u) z = pullback.snd p (z ≫ u) := by
    rw [← iteratedPullbackIso_snd p u z, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have h := prestableFieldFibre_of_iso (hp L z) e.symm hq
  rw [hz] at h
  exact prestableFieldFibre_of_finiteSeparableFieldChange p y h

end WP.AlgebraicGeometry.MarkedCurves

import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleFrameScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatNodeNormalizationResidue
import Mathlib.Algebra.Polynomial.Taylor

/-! A rational point of the actual normalized smooth affine curve admits an
actual affine open with an étale parameter vanishing at the given point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

private abbrev ground (A : Type) [CommRing A] [Algebra K A] :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

private abbrev point (e : B →ₐ[K] K) := Spec.map (CommRingCat.ofHom e.toRingHom)

private theorem over_ground {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ground (K := K) R = ground S := by
  rw [ground, ground, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun k => f.commutes k

private theorem point_ground (e : B →ₐ[K] K) : point e ≫ ground (K := K) B = 𝟙 _ := by
  rw [over_ground e, ground, Algebra.algebraMap_self]
  exact Spec.map_id _

private def chartMap {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (a : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))
    (ha : a ≫ ground (K := K) R = ground S) : R →ₐ[K] S :=
  { (Spec.preimage a).hom with
    commutes' := fun k => by
      have h : CommRingCat.ofHom (algebraMap K R) ≫ Spec.preimage a =
          CommRingCat.ofHom (algebraMap K S) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage]
        exact ha
      exact ConcreteCategory.congr_hom h k }

set_option maxHeartbeats 2800000 in
-- Remove the actual residue of the originally selected étale parameter.
private theorem exists_centered_parameter {T : Type} [CommRing T] [Algebra K T]
    (ρ : T →ₐ[K] K) (h : (algebraMap K T).IsStandardSmoothOfRelativeDimension 1) :
    ∃ v : Polynomial K →ₐ[K] T, v.toRingHom.Etale ∧ ρ.comp v = atOrigin K := by
  obtain ⟨g, hg, hE⟩ := h.exists_etale_mvPolynomial
  let G : MvPolynomial (Fin 1) K →ₐ[K] T :=
    { g with commutes' := fun k => RingHom.congr_fun hg k }
  let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm
  let H := G.comp e.toAlgHom
  let z := ρ (H X)
  let shift := Polynomial.taylorEquiv (-z)
  let v := H.comp shift.toAlgHom
  refine ⟨v, ?_, ?_⟩
  · exact RingHom.Etale.respectsIso.2 _ shift.toRingEquiv
      (RingHom.Etale.respectsIso.2 _ e.toRingEquiv hE)
  · apply Polynomial.algHom_ext
    change ρ (H (taylor (-z) X)) = (atOrigin K) X
    rw [taylor_X, map_add]
    change ρ (H X + H (algebraMap K (Polynomial K) (-z))) = (atOrigin K) X
    rw [H.commutes, map_add, ρ.commutes, Algebra.algebraMap_self, RingHom.id_apply, atOrigin_apply]
    simp [z]

set_option maxRecDepth 3950 in
set_option maxHeartbeats 3500000 in
-- Take the actual standard smooth open of the original affine normalization through its given point.
/-- The original rational point has a centered original affine branch chart, with one étale map
to the original normalization and one étale parameter on the affine line. -/
theorem actualSmoothRationalBranchChart_exists (e : B →ₐ[K] K)
    [SmoothOfRelativeDimension 1 (ground (K := K) B)] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T)
      (a : B →ₐ[K] T) (v : Polynomial K →ₐ[K] T) (ρ : T →ₐ[K] K),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom a.toRingHom)) ∧ v.toRingHom.Etale ∧
      ρ.comp a = e ∧ ρ.comp v = atOrigin K := by
  let q := ground (K := K) B
  let x := point e (IsLocalRing.closedPoint K)
  obtain ⟨U, _, V, hV, hx, hVU, hStd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := q) x
  have hU : U = ⊤ := by
    have hqx : q x ∈ U := hVU hx
    apply top_unique
    intro w _
    exact (Subsingleton.elim (q x) w) ▸ hqx
  subst U
  let T := Γ(Spec (CommRingCat.of B), V)
  let _ : Algebra K T := (affineGroundConstants q V).hom.toAlgebra
  have hStd' : (algebraMap K T).IsStandardSmoothOfRelativeDimension 1 := by
    let eK := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm
    change ((q.appLE ⊤ V hVU).hom.comp eK.toRingHom).IsStandardSmoothOfRelativeDimension 1
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).2 _ _ hStd
  let a := hV.fromSpec
  have ha : a ≫ q = ground (K := K) T := by
    change a ≫ q = Spec.map (affineGroundConstants q V)
    rw [← ActualRelativeCanonicalModuleFrame.specPreimage_affineGroundConstants hV,
      Spec.map_preimage]
  have hx' : x ∈ Set.range a := by
    rw [hV.range_fromSpec]
    exact hx
  have hRange : Set.range (point e) ⊆ Set.range a := by
    rintro _ ⟨w, rfl⟩
    exact (Subsingleton.elim w (IsLocalRing.closedPoint K)).symm ▸ hx'
  let p := IsOpenImmersion.lift a (point e) hRange
  have hp : p ≫ a = point e := IsOpenImmersion.lift_fac a (point e) hRange
  have hpGround : p ≫ ground (K := K) T = ground (K := K) K := by
    rw [← ha, ← Category.assoc, hp, point_ground e, ground, Algebra.algebraMap_self]
    exact (Spec.map_id (CommRingCat.of K)).symm
  let a₀ := chartMap (K := K) (R := B) (S := T) a ha
  let ρ := chartMap (K := K) (R := T) (S := K) p hpGround
  obtain ⟨v, hv, hvρ⟩ := exists_centered_parameter ρ hStd'
  have hρ : ρ.comp a₀ = e := by
    apply AlgHom.coe_ringHom_injective
    have h : Spec.preimage a ≫ Spec.preimage p = CommRingCat.ofHom e.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hp]
    exact congrArg CommRingCat.Hom.hom h
  refine ⟨T, inferInstance, inferInstance, a₀, v, ρ, ?_, hv, hρ, hvρ⟩
  change IsOpenImmersion (Spec.map (Spec.preimage a))
  rw [Spec.map_preimage]
  infer_instance

end WP.AlgebraicGeometry

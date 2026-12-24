import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionStalkParameters
import Papers.WP.Proof.AlgebraicGeometry.RelativeFibreStalk

/-! The singular-point jets give principal maximal ideals on the literal
scheme-theoretic fibres of the original finite projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Opposite
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.GroundSections WP.Geometry.Prestable WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev chart := linePolynomialChart K true
private abbrev chartOpen := (chart (K := K)).opensRange
private abbrev coord := linePositivePowerChartCoordinate K true

set_option maxHeartbeats 1300000 in
-- Compare both application maps using the actual open and the literal polynomial coordinate.
/-- The finite chart factorization gives the actual pullback of the
original affine-line coordinate as the specified source section. -/
theorem actualProjectionFiniteChart_coordinate
    (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (β : Γ(X, V))
    (E : X ⟶ projectiveLine K) (hVE : V ≤ E ⁻¹ᵁ chartOpen (K := K))
    (hChart : V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv β) ≫ chart (K := K)) :
    E.appLE (chartOpen (K := K)) V hVE (coord (K := K)) = β := by
  let P := CommRingCat.of (Polynomial K)
  let f := sectionMorphism (V.ι ≫ q) (V.topIso.inv β)
  let γ := chart (K := K)
  let W := γ.opensRange
  let hγ : (⊤ : (Spec P).Opens) ≤ γ ⁻¹ᵁ W := γ.preimage_opensRange.ge
  have hImg : γ.appLE W ⊤ hγ (coord (K := K)) = (Scheme.ΓSpecIso P).inv Polynomial.X := by
    rw [← imageSections_inv γ]
    change (IsOpenImmersion.ΓIsoTop γ).inv ((affineImageSectionsIso γ).inv Polynomial.X) = _
    simp only [affineImageSectionsIso, Iso.trans_inv, Iso.symm_inv]
    change (IsOpenImmersion.ΓIsoTop γ).inv ((IsOpenImmersion.ΓIsoTop γ).hom
      ((Scheme.ΓSpecIso P).inv Polynomial.X)) = _
    exact Iso.hom_inv_id_apply _ _
  have hBase : f.appTop ((Scheme.ΓSpecIso P).inv Polynomial.X) = V.topIso.inv β := by
    have h := ConcreteCategory.congr_hom (sectionMorphism_coordinates (V.ι ≫ q)
      (V.topIso.inv β)) Polynomial.X
    exact h.trans (Polynomial.eval₂_X _ _)
  have hMap (g : V.toScheme ⟶ projectiveLine K) (hg : g = f ≫ γ)
      (h : (⊤ : V.toScheme.Opens) ≤ g ⁻¹ᵁ W) :
      g.appLE W ⊤ h (coord (K := K)) = V.topIso.inv β := by
    subst g
    have hComp := Scheme.Hom.appLE_comp_appLE f γ W ⊤ ⊤ hγ (by simp)
    have hF : f.appLE ⊤ ⊤ (by simp) = f.appTop :=
      (Scheme.Hom.app_eq_appLE f).symm
    rw [← hComp, CommRingCat.comp_apply, hImg, hF, hBase]
  have hIV : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
    simp only [Scheme.Opens.ι, Scheme.ofRestrict_appLE, Scheme.Opens.topIso_inv]
    rfl
  have hComp :=
    Scheme.Hom.appLE_comp_appLE V.ι E W V ⊤ hVE V.ι_preimage_self.ge
  have hTop : (⊤ : V.toScheme.Opens) ≤ (V.ι ≫ E) ⁻¹ᵁ W := by
    rw [Scheme.Hom.comp_preimage]
    exact V.ι_preimage_self.ge.trans (V.ι.preimage_mono hVE)
  have h := hMap (V.ι ≫ E) hChart hTop
  rw [← hComp, CommRingCat.comp_apply, hIV] at h
  exact (ConcreteCategory.bijective_of_isIso V.topIso.inv).injective h

set_option maxHeartbeats 1500000 in
-- The germ of the prescribed section comes from the target maximal ideal via the actual stalk map.
/-- If the original finite coordinate is part of the two original generators
at a singular point, its literal projection fibre has a principal maximal ideal. -/
theorem actualProjectionSingularFibre_maximalIdeal_principal
    (q : X ⟶ Spec (CommRingCat.of K)) [IsLocallyNoetherian X]
    (E : X ⟶ projectiveLine K) (V : X.Opens) (β : Γ(X, V))
    (hEV : E ⁻¹ᵁ chartOpen (K := K) = V)
    (hChart : V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv β) ≫ chart (K := K))
    (x : X) (hx : x ∈ V) (v : X.presheaf.stalk x)
    (hPair : maximalIdeal (X.presheaf.stalk x) = Ideal.span {X.presheaf.germ V x hx β, v}) :
    (maximalIdeal ((E.fiber (E x)).presheaf.stalk (E.asFiber x))).IsPrincipal := by
  let W := chartOpen (K := K)
  let ρ := (relativeFibreStalkMap E x).hom
  let t := X.presheaf.germ V x hx β
  have hVE : V ≤ E ⁻¹ᵁ W := hEV.ge
  have hβ := actualProjectionFiniteChart_coordinate q V β E hVE hChart
  have hxW : E x ∈ W := hVE hx
  let z := (projectiveLine K).presheaf.germ W (E x) hxW (coord (K := K))
  have hz : E.stalkMap x z = t := by
    change E.stalkMap x ((projectiveLine K).presheaf.germ W (E x) hxW (coord (K := K))) = t
    rw [Scheme.Hom.germ_stalkMap_apply]
    have hRes := ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE hVE) x hx) (E.app W
      (coord (K := K)))
    change X.presheaf.germ V x hx (E.appLE W V hVE (coord (K := K))) =
      X.presheaf.germ (E ⁻¹ᵁ W) x hxW (E.app W (coord (K := K))) at hRes
    rw [← hRes, hβ]
  have htM : t ∈ maximalIdeal (X.presheaf.stalk x) := by
    rw [hPair]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hzM : z ∈ maximalIdeal ((projectiveLine K).presheaf.stalk (E x)) := by
    rw [← maximalIdeal_comap (E.stalkMap x).hom]
    change E.stalkMap x z ∈ maximalIdeal (X.presheaf.stalk x)
    rwa [hz]
  have ht : ρ t = 0 := by
    change t ∈ RingHom.ker (relativeFibreStalkMap E x).hom
    rw [relativeFibreStalkMap_kernel, ← hz]
    exact Ideal.mem_map_of_mem _ hzM
  refine ⟨ρ v, ?_⟩
  exact actualLocalFibre_maximalIdeal_principal ρ (relativeFibreStalkMap_surjective E x)
    t v t hPair (by rw [sub_self]; exact Ideal.zero_mem _) ht

/-- A genuine finite flat projection of the original proper nodal curve
has curvilinear scheme-theoretic fibre stalks at every original singular point. -/
theorem exists_actualNodalFiniteFlatProjection_curvilinearSingularFibres
    [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    (F : PrestableFieldFibre q genus) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
      ∀ x : X, x ∉ q.smoothLocus →
        (maximalIdeal ((E.fiber (E x)).presheaf.stalk (E.asFiber x))).IsPrincipal := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨E, V, β, hE, hFin, hFlat, hEV, hChart, hStalk⟩ :=
    exists_actualNodalFiniteFlatProjection_singularParameters q F
  refine ⟨E, hE, hFin, hFlat, fun x hx => ?_⟩
  obtain ⟨hxV, v, hv⟩ := hStalk x hx
  exact actualProjectionSingularFibre_maximalIdeal_principal q E V β hEV hChart x hxV v hv

end WP.AlgebraicGeometry.MarkedCurves

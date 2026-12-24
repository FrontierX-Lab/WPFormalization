import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothSchemeFiniteAtlasApproximation
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAffineCoverCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientAffineLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionSmoothFibres

/-! The whole original smooth scheme over an affine field-algebra base
has a genuine smooth scheme model over a Noetherian coefficient subalgebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

private abbrev D := (affineFiniteCoefficientRingDiagram K R).op ⋙ Scheme.Spec
private abbrev C := affineFiniteCoefficientSchemeCone K R
private abbrev Stage (s : Finset R) := Over.forget (op s) ⋙ D K R

private def stageTransition (s : Finset R) :
    Stage K R s ⟶ (Functor.const (Over (op s))).obj ((D K R).obj (op s)) where
  app j := (D K R).map j.hom
  naturality := by
    intro j k f
    change (D K R).map f.left ≫ (D K R).map k.hom = (D K R).map j.hom ≫ 𝟙 _
    rw [← Functor.map_comp, Over.w, Category.comp_id]

private theorem exists_actualSchemeModel_from_finiteCoefficientCharts {X : Scheme.{0}}
    (Q : MorphismProperty Scheme.{0}) [MorphismProperty.IsStableUnderBaseChange Q]
    [IsZariskiLocalAtSource Q] (g : X ⟶ Spec (CommRingCat.of R)) [QuasiSeparated g]
    (s : Finset R) (U : X.OpenCover.{0}) [Finite U.I₀]
    {A : U.I₀ → Scheme.{0}} (p : ∀ i, A i ⟶
      Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)))
    (hAff : ∀ i, IsAffine (A i)) (hQ : ∀ i, Q (p i))
    [∀ i, LocallyOfFinitePresentation (p i)]
    (E : ∀ i, U.X i ≅ pullback (p i) (Spec.map (CommRingCat.ofHom
      (algebraMap (affineFiniteCoefficientAlgebra K R s) R))))
    (hE : ∀ i, (E i).hom ≫ pullback.snd _ _ = U.f i ≫ g) :
    ∃ (s : Finset R) (Y : Scheme.{0})
      (p : Y ⟶ Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)))
      (E : X ≅ pullback (Spec.map (CommRingCat.ofHom
          (algebraMap (affineFiniteCoefficientAlgebra K R s) R))) p),
      Q p ∧ E.hom ≫ pullback.fst _ _ = g := by
  let F := Stage K R s
  let t := stageTransition K R s
  let c := (C K R).whisker (Over.forget (op s))
  let q : Spec (CommRingCat.of R) ⟶ (D K R).obj (op s) := (C K R).π.app (op s)
  let hc : IsLimit c := (Functor.Initial.isLimitWhiskerEquiv (Over.forget (op s)) (C K R)).symm
    (affineFiniteCoefficientSchemeCone_isLimit K R)
  have hq (j : Over (op s)) : c.π.app j ≫ t.app j = q := (C K R).w j.hom
  have _ (i : U.I₀) : IsAffine (A i) := hAff i
  have hAffineMap (i : U.I₀) : IsAffineHom (p i) := inferInstance
  let e (i : U.I₀) : U.X i ≅ pullback q (p i) := E i ≪≫ pullbackSymmetry _ _
  have he (i : U.I₀) : (e i).hom ≫ pullback.fst q (p i) = U.f i ≫ g := by
    change ((E i).hom ≫ (pullbackSymmetry (p i) q).hom) ≫ pullback.fst q (p i) = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact hE i
  have _ (i : U.I₀) : IsAffine (pullback q (p i)) := by
    have _ : IsAffineHom (pullback.fst q (p i)) :=
      MorphismProperty.pullback_fst q (p i) (hAffineMap i)
    exact isAffine_of_isAffineHom (pullback.fst q (p i))
  have _ (i : U.I₀) : IsAffine (U.X i) := IsAffine.of_isIso (e i).hom
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated g
  have _ (i j : U.I₀) : CompactSpace ↥(pullback (U.f i) (U.f j)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (U.f i) (U.f j))
  have _ {i j : Over (op s)} (u : i ⟶ j) : IsAffineHom (F.map u) := by
    change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K R).map u.left.unop))
    infer_instance
  have _ (j : Over (op s)) : IsNoetherian (F.obj j) := by
    change IsNoetherian (Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R j.left.unop)))
    have := affineFiniteCoefficientAlgebra_isNoetherian K R j.left.unop
    infer_instance
  obtain ⟨j, Y, f, iso, hProperty, hBase⟩ :=
    exists_actualSchemeModel_with_property_of_finiteAffineChartModels F t c q hq g U p Q hQ hc e he
  exact ⟨j.left.unop, Y, f, iso, hProperty, hBase⟩

/-- An actual quasi-compact quasi-separated smooth scheme over an affine
field-algebra base descends to a whole smooth scheme over one actual
Noetherian coefficient subalgebra, with the original Cartesian comparison. -/
theorem exists_actualSmoothFiniteCoefficientSchemeModel {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [Smooth g] [QuasiCompact g] [QuasiSeparated g] :
    ∃ (s : Finset R) (Y : Scheme.{0})
      (p : Y ⟶ Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)))
      (E : X ≅ pullback (Spec.map (CommRingCat.ofHom
          (algebraMap (affineFiniteCoefficientAlgebra K R s) R))) p),
      Smooth p ∧ E.hom ≫ pullback.fst _ _ = g := by
  classical
  obtain ⟨s, U, hU, M⟩ := actualSmoothAffineCover_models_over_common_finiteCoefficients
    (K := K) g
  choose A p hAff hSm E hE using M
  have _ (i : U.I₀) : LocallyOfFinitePresentation (p i) := by
    let _ : Smooth (p i) := hSm i
    infer_instance
  exact exists_actualSchemeModel_from_finiteCoefficientCharts K R @Smooth g s U p hAff hSm E hE

/-- An actual quasi-compact quasi-separated finitely presented scheme over an affine
field-algebra base descends to a whole finitely presented scheme over one actual
Noetherian coefficient subalgebra, with the original Cartesian comparison. -/
theorem exists_actualFinitelyPresentedFiniteCoefficientSchemeModel {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g]
    [QuasiCompact g] [QuasiSeparated g] :
    ∃ (s : Finset R) (Y : Scheme.{0})
      (p : Y ⟶ Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)))
      (E : X ≅ pullback (Spec.map (CommRingCat.ofHom
          (algebraMap (affineFiniteCoefficientAlgebra K R s) R))) p),
      LocallyOfFinitePresentation p ∧ E.hom ≫ pullback.fst _ _ = g := by
  classical
  obtain ⟨s, U, hU, M⟩ := actualFinitelyPresentedAffineCover_models_over_common_finiteCoefficients
    (K := K) g
  choose A p hAff hFP E hE using M
  have _ (i : U.I₀) : LocallyOfFinitePresentation (p i) := hFP i
  exact exists_actualSchemeModel_from_finiteCoefficientCharts K R
    @LocallyOfFinitePresentation g s U p hAff hFP E hE

/-- The whole original stable trinion over an arbitrary complex affine
base has an actual smooth model over a finite coefficient ring. -/
theorem exists_actualStableTrinionSmoothFiniteCoefficientSchemeModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) [Algebra ℂ R] :
    ∃ (s : Finset R) (Y : Scheme.{0})
      (p : Y ⟶ Spec (CommRingCat.of (affineFiniteCoefficientAlgebra ℂ R s)))
      (E : F.prestable.curve ≅ pullback (Spec.map (CommRingCat.ofHom
          (algebraMap (affineFiniteCoefficientAlgebra ℂ R s) R))) p),
      Smooth p ∧ E.hom ≫ pullback.fst _ _ = F.prestable.projection := by
  have _ : Smooth F.prestable.projection :=
    actualStableTrinionFamily_smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) F
  have _ : IsProper F.prestable.projection := F.prestable.proper
  exact exists_actualSmoothFiniteCoefficientSchemeModel ℂ R F.prestable.projection

end WP.AlgebraicGeometry.MarkedCurves

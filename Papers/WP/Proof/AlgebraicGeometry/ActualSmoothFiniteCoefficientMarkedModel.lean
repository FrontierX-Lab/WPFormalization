import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFiniteCoefficientSchemeModel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteLimitSections

/-! The finite-stage smooth model of the whole original scheme may
retain any finite family of its actual sections. -/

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

private def stageMap (s : Finset R) :
    Stage K R s ⟶ (Functor.const (Over (op s))).obj ((D K R).obj (op s)) where
  app j := (D K R).map j.hom
  naturality := by
    intro j k f
    change (D K R).map f.left ≫ (D K R).map k.hom = (D K R).map j.hom ≫ 𝟙 _
    rw [← Functor.map_comp, Over.w, Category.comp_id]

private abbrev mapToStage (s : Finset R) :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (affineFiniteCoefficientAlgebra K R s) R))

/-- The whole original smooth scheme and any finite family of its ordered
sections descend together, preserving the literal Cartesian readout. -/
theorem exists_actualSmoothFiniteCoefficientMarkedModel {X : Scheme.{0}}
    (g : X ⟶ Spec (CommRingCat.of R)) [Smooth g] [QuasiCompact g] [QuasiSeparated g]
    {J : Type} [Finite J] (σ : ∀ _ : J, Spec (CommRingCat.of R) ⟶ X)
    (hσ : ∀ j, σ j ≫ g = 𝟙 _) :
    ∃ (s : Finset R) (Y : Scheme.{0})
      (p : Y ⟶ Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)))
      (E : X ≅ pullback (mapToStage K R s) p)
      (τ : ∀ _ : J, Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s)) ⟶ Y),
      Smooth p ∧ E.hom ≫ pullback.fst _ _ = g ∧
        (∀ j, τ j ≫ p = 𝟙 _) ∧
        ∀ j, σ j ≫ E.hom ≫ pullback.snd _ _ = mapToStage K R s ≫ τ j := by
  obtain ⟨s, Y, p, E, hSm, hE⟩ := exists_actualSmoothFiniteCoefficientSchemeModel K R g
  let I := Over (op s)
  let F := Stage K R s
  let t := stageMap K R s
  let c := (C K R).whisker (Over.forget (op s))
  let q := mapToStage K R s
  have hEg : E.hom ≫ pullback.fst q p = g := hE
  have hq (j : I) : c.π.app j ≫ t.app j = q := (C K R).w j.hom
  let hc : IsLimit c := (Functor.Initial.isLimitWhiskerEquiv (Over.forget (op s)) (C K R)).symm
    (affineFiniteCoefficientSchemeCone_isLimit K R)
  have _ : Smooth p := hSm
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (F.map u) := by
    change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K R).map u.left.unop))
    infer_instance
  have _ (j : I) : IsAffine (F.obj j) := by
    change IsAffine (Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R j.left.unop)))
    infer_instance
  have _ (j : I) : CompactSpace ↥(F.obj j) := inferInstance
  have _ (j : I) : QuasiSeparatedSpace ↥(F.obj j) := inferInstance
  obtain ⟨i, τ, E', hBase, hτ, hRead⟩ :=
    exists_actualMarkedSchemeModel_at_finiteStage F t c q hq p hc g E hEg σ hσ
  exact ⟨i.left.unop, _, pullback.fst (t.app i) p, E', τ, inferInstance, hBase, hτ, hRead⟩

/-- The actual original stable trinion over every complex affine base
has a whole smooth finite-coefficient model carrying all three
original ordered marks. -/
theorem exists_actualStableTrinionSmoothFiniteCoefficientMarkedModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3) [Algebra ℂ R] :
    ∃ (s : Finset R) (Y : Scheme.{0})
      (p : Y ⟶ Spec (CommRingCat.of (affineFiniteCoefficientAlgebra ℂ R s)))
      (E : F.prestable.curve ≅ pullback (mapToStage ℂ R s) p)
      (τ : Fin 3 → (Spec (CommRingCat.of (affineFiniteCoefficientAlgebra ℂ R s)) ⟶ Y)),
      Smooth p ∧ E.hom ≫ pullback.fst _ _ = F.prestable.projection ∧
        (∀ j, τ j ≫ p = 𝟙 _) ∧ ∀ j,
        F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = mapToStage ℂ R s ≫ τ j := by
  have _ : Smooth F.prestable.projection :=
    actualStableTrinionFamily_smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) F
  have _ : IsProper F.prestable.projection := F.prestable.proper
  exact exists_actualSmoothFiniteCoefficientMarkedModel ℂ R F.prestable.projection
    F.prestable.marks F.prestable.section_eq

end WP.AlgebraicGeometry.MarkedCurves

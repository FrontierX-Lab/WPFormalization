import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorBaseChange

/-! The ideal and positive line of the actual section are transported under
an actual isomorphism preserving that section. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Module transport is the genuine scheme pushforward along an isomorphism. -/
def actualModulePushforwardEquiv {X Y : Scheme.{0}} (f : X ≅ Y) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward f.hom)
    (Scheme.Modules.pushforward f.inv)
    ((Scheme.Modules.pushforwardId X).symm ≪≫
      Scheme.Modules.pushforwardCongr f.hom_inv_id.symm ≪≫
      (Scheme.Modules.pushforwardComp f.hom f.inv).symm)
    (Scheme.Modules.pushforwardComp f.inv f.hom ≪≫
      Scheme.Modules.pushforwardCongr f.inv_hom_id ≪≫ Scheme.Modules.pushforwardId Y)

/-- An actual isomorphism of the total scheme transports the original
section ideal to the kernel of the transported section evaluation. -/
def actualSectionIdeal_pushforwardIso_of_iso {S X Y : Scheme.{0}} (τ : S ⟶ X) (f : X ≅ Y) :
    ideal (τ ≫ f.hom) ≅ (Scheme.Modules.pushforward f.hom).obj (ideal τ) := by
  let ψ := evaluation f.hom
  have hψ : IsIso ψ := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (ConcreteCategory.bijective_of_isIso (f.hom.app U))
  let j := ((Scheme.Modules.pushforwardComp τ f.hom).app (unit S)).symm
  have comm : evaluation (τ ≫ f.hom) ≫ j.hom =
      ψ ≫ (Scheme.Modules.pushforward f.hom).map (evaluation τ) := by
    apply Scheme.Modules.hom_ext
    intro U
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      show j.hom.app U = 𝟙 _ from rfl, Category.comp_id]
    rfl
  exact kernel.mapIso _ _ (asIso ψ) j comm ≪≫
    (PreservesKernel.iso (Scheme.Modules.pushforward f.hom) (evaluation τ)).symm

/-- Pullback along a true isomorphism preserves the ideal of the same
mark, as an actual sheaf of modules on the original schemes. -/
def actualSectionIdeal_pullbackIso_of_iso {S X Y : Scheme.{0}} (τ : S ⟶ X)
    (σ : S ⟶ Y) (f : X ≅ Y) (h : τ ≫ f.hom = σ) :
    (Scheme.Modules.pullback f.hom).obj (ideal σ) ≅ ideal τ := by
  let E := actualModulePushforwardEquiv f
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f.hom).leftAdjointUniq E.symm.toAdjunction
  exact a.app _ ≪≫
    E.inverse.mapIso (eqToIso (congrArg ideal h.symm) ≪≫
      actualSectionIdeal_pushforwardIso_of_iso τ f) ≪≫
    E.symm.counitIso.app _

/-- The positive Cartier line of the actual mark is transported by every
scheme isomorphism respecting that mark. -/
def actualSingleMarkDivisorLine_pullbackIso_of_markedIso {S : Scheme.{0}} {g n : ℕ}
    (F G : StableMarkedCurveFamily S g n)
    (f : F.prestable.curve ≅ G.prestable.curve) (k : Fin n)
    (h : F.prestable.marks k ≫ f.hom = G.prestable.marks k) :
    (Scheme.Modules.pullback f.hom).obj (actualSingleMarkDivisorLine G k) ≅
      actualSingleMarkDivisorLine F k := by
  let : IsIso (Pullback.comparison f.hom (ideal (G.prestable.marks k)) (unit G.prestable.curve)) :=
    actualSingleMarkDivisorLine_homComparison_isIso_over_any_base G k f.hom
  exact asIso (Pullback.comparison f.hom (ideal (G.prestable.marks k)) (unit G.prestable.curve)) ≪≫
    Pullback.homIso F.prestable.curve
      (actualSectionIdeal_pullbackIso_of_iso (F.prestable.marks k) (G.prestable.marks k) f h)
      (WP.Geometry.GlobalConormal.unitPullbackIso f.hom)

/-- The original section ideal's pushforward transport respects its
literal inclusion in the original structure module. -/
theorem actualSectionIdeal_pushforwardIso_of_iso_inclusion {S X Y : Scheme.{0}}
    (τ : S ⟶ X) (f : X ≅ Y) :
    (actualSectionIdeal_pushforwardIso_of_iso τ f).hom ≫
      (Scheme.Modules.pushforward f.hom).map (inclusion τ) =
        inclusion (τ ≫ f.hom) ≫ evaluation f.hom := by
  rw [actualSectionIdeal_pushforwardIso_of_iso, Iso.trans_hom, Category.assoc,
    Iso.symm_hom, PreservesKernel.iso_inv_ι, kernel.mapIso_hom,
    kernel.lift_ι]
  rfl

private theorem actualSectionIdeal_pullbackIso_adjoint {S X Y : Scheme.{0}}
    (τ : S ⟶ X) (f : X ≅ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction f.hom).homEquiv _ _
      (actualSectionIdeal_pullbackIso_of_iso τ (τ ≫ f.hom) f rfl).hom =
    (actualSectionIdeal_pushforwardIso_of_iso τ f).hom := by
  let E := actualModulePushforwardEquiv f
  let A := Scheme.Modules.pullbackPushforwardAdjunction f.hom
  let a := A.leftAdjointUniq E.symm.toAdjunction
  let j := (actualSectionIdeal_pushforwardIso_of_iso τ f).hom
  have hj : (actualSectionIdeal_pullbackIso_of_iso τ (τ ≫ f.hom) f rfl).hom =
      a.hom.app (ideal (τ ≫ f.hom)) ≫ E.inverse.map j ≫ E.symm.counitIso.hom.app (ideal τ) := by
    simp only [actualSectionIdeal_pullbackIso_of_iso, Eq.symm, eqToIso_refl, Iso.refl_trans,
      Iso.trans_hom, Functor.mapIso_hom]
    rfl
  rw [hj, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    ← Adjunction.homEquiv_unit]
  exact Equiv.apply_symm_apply (E.symm.toAdjunction.homEquiv _ _) j

/-- The actual pulled kernel comparison along a marked scheme isomorphism
commutes with the original inclusions into the genuine unit module. -/
theorem actualSectionIdeal_pullbackIso_of_iso_inclusion {S X Y : Scheme.{0}} (τ : S ⟶ X)
    (σ : S ⟶ Y) (f : X ≅ Y) (h : τ ≫ f.hom = σ) :
    (actualSectionIdeal_pullbackIso_of_iso τ σ f h).hom ≫ inclusion τ =
      (Scheme.Modules.pullback f.hom).map (inclusion σ) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso f.hom).hom := by
  subst σ
  let A := Scheme.Modules.pullbackPushforwardAdjunction f.hom
  have hUnit : A.homEquiv _ _ (WP.Geometry.GlobalConormal.unitPullbackIso f.hom).hom =
      evaluation f.hom := Equiv.apply_symm_apply _ _
  apply (A.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    hUnit, actualSectionIdeal_pullbackIso_adjoint,
    actualSectionIdeal_pushforwardIso_of_iso_inclusion]

end WP.AlgebraicGeometry.MarkedCurves

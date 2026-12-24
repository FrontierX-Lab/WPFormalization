import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChangeSections

/-! Genuine affine open restriction of global sections of a quasi-coherent module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {A B : CommRingCat.{u}} (f : A ⟶ B) [IsOpenImmersion (Spec.map f)]
  (M : (Spec A).Modules) [M.IsQuasicoherent]

private abbrev F := Scheme.Modules.restrictFunctor (Spec.map f)
private abbrev G (R : CommRingCat.{u}) := moduleSpecΓFunctor (R := R)

private def restrictAdjoint :
    tilde.functor A ⋙ F f ⊣ Scheme.Modules.pushforward (Spec.map f) ⋙ G A :=
  (tilde.adjunction (R := A)).comp (Scheme.Modules.restrictAdjunction (Spec.map f))

private def tensorAdjoint :
    ModuleCat.extendScalars f.hom ⋙ tilde.functor B ⊣ G B ⋙ ModuleCat.restrictScalars f.hom :=
  (ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := B))

private def tildeRestrictIso :
    tilde.functor A ⋙ F f ≅ ModuleCat.extendScalars f.hom ⋙ tilde.functor B :=
  Adjunction.leftAdjointUniq
    ((restrictAdjoint f).ofNatIsoRight (affinePushforwardGlobalSectionsIso f)) (tensorAdjoint f)

private theorem tildeRestrictIso_homEquiv
    (N : (Spec B).Modules) (X : ModuleCat A) (g : (F f).obj (tilde X) ⟶ N) :
    (restrictAdjoint f).homEquiv X N g ≫ (affinePushforwardGlobalSectionsIso f).hom.app N =
      (tensorAdjoint f).homEquiv X N ((tildeRestrictIso f).inv.app X ≫ g) := by
  let adj₀ := (restrictAdjoint f).ofNatIsoRight (affinePushforwardGlobalSectionsIso f)
  let adj₁ := tensorAdjoint f
  let e := tildeRestrictIso f
  have h : adj₀.homEquiv X N g = adj₁.homEquiv X N (e.inv.app X ≫ g) := by
    calc
      _ = adj₀.homEquiv X N (e.hom.app X ≫ e.inv.app X ≫ g) := by rw [e.hom_inv_id_app_assoc]
      _ = adj₀.homEquiv X _ (e.hom.app X) ≫
          (G B ⋙ ModuleCat.restrictScalars f.hom).map (e.inv.app X ≫ g) :=
        adj₀.homEquiv_naturality_right _ _
      _ = _ := by rw [show adj₀.homEquiv X _ (e.hom.app X) = adj₁.unit.app X from
        Adjunction.homEquiv_leftAdjointUniq_hom_app adj₀ adj₁ X, Adjunction.homEquiv_unit]
  exact (Adjunction.homEquiv_ofNatIsoRight_apply (restrictAdjoint f) _ _).symm.trans h

/-- Genuine sections on an affine open of an affine scheme are scalar extension of the
original sections. The coefficient homomorphism is the actual map defining the immersion. -/
def affineQuasicoherentSectionScalarChange :
    (ModuleCat.extendScalars f.hom).obj ((G A).obj M) ≅ (G B).obj (M.restrict (Spec.map f)) := by
  let i := asIso M.fromTildeΓ
  exact (tilde.toTildeΓNatIso.app _ ) ≪≫
    (G B).mapIso ((tildeRestrictIso f).app ((G A).obj M)).symm ≪≫
    (G B).mapIso ((F f).mapIso i)

/-- On (1 \otimes m), the isomorphism is the unit of restriction of the original section.
In particular its value is the usual restriction to the image open. -/
theorem affineQuasicoherentSectionScalarChange_unit (m : (G A).obj M) :
    let adj := Scheme.Modules.restrictAdjunction (Spec.map f)
    (affineQuasicoherentSectionScalarChange f M).hom
      ((ModuleCat.extendRestrictScalarsAdj f.hom).unit.app ((G A).obj M) m) =
      ((G A).map (adj.unit.app M) ≫ (affinePushforwardGlobalSectionsIso f).hom.app
        (M.restrict (Spec.map f))) m := by
  let N := M.restrict (Spec.map f)
  let X := (G A).obj M
  let g : (F f).obj (tilde X) ⟶ N := (F f).map M.fromTildeΓ
  let adj := Scheme.Modules.restrictAdjunction (Spec.map f)
  have h := tildeRestrictIso_homEquiv f N X g
  have hRestrict : (restrictAdjoint f).homEquiv X N g = (G A).map (adj.unit.app M) := by
    change (tilde.adjunction (R := A)).homEquiv X _ (adj.homEquiv (tilde X) N g) = _
    have hUnit : adj.homEquiv (tilde X) N g = M.fromTildeΓ ≫ adj.unit.app M := by
      calc
        _ = adj.homEquiv (tilde X) N ((F f).map M.fromTildeΓ ≫ 𝟙 N) := by rw [Category.comp_id]
        _ = M.fromTildeΓ ≫ adj.homEquiv M N (𝟙 N) := adj.homEquiv_naturality_left M.fromTildeΓ (𝟙 N)
        _ = _ := by
          rw [Adjunction.homEquiv_unit, (Scheme.Modules.pushforward (Spec.map f)).map_id N]
          exact congrArg (M.fromTildeΓ ≫ ·) (Category.comp_id (adj.unit.app M))
    rw [hUnit, (tilde.adjunction (R := A)).homEquiv_naturality_right]
    suffices (tilde.adjunction (R := A)).homEquiv X M M.fromTildeΓ = 𝟙 X by rw [this, Category.id_comp]
    rw [Adjunction.homEquiv_unit]
    exact (tilde.adjunction (R := A)).right_triangle_components M
  rw [hRestrict] at h
  exact congrArg (fun k : X ⟶ (ModuleCat.restrictScalars f.hom).obj ((G B).obj N) => k m) h.symm

end WP.AlgebraicGeometry.MarkedCurves

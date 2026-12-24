import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChangeSections

/-! Actual sections of a quasi-coherent module on an affine scheme commute
with arbitrary affine pullback, compatibly with the pullback adjunction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {A B : CommRingCat.{u}} (f : A ⟶ B) (M : (Spec A).Modules) [M.IsQuasicoherent]

private abbrev P := Scheme.Modules.pullback (Spec.map f)
private abbrev G (A : CommRingCat.{u}) := moduleSpecΓFunctor (R := A)

/-- The canonical scalar extension of the original sections is isomorphic to
the genuine sections of the actual affine pullback. -/
def actualAffineModulePullbackSectionsIso :
    (ModuleCat.extendScalars f.hom).obj ((G A).obj M) ≅ (G B).obj ((P f).obj M) :=
  (tilde.toTildeΓNatIso.app _) ≪≫
    (G B).mapIso ((affineAssociatedModuleBaseChangeIso f).app ((G A).obj M)).symm ≪≫
    (G B).mapIso ((P f).mapIso (asIso M.fromTildeΓ))

/-- On the actual original sections, the unit of ordinary extension of
scalars agrees with the unit of the original scheme pullback adjunction. -/
theorem actualAffineModulePullbackSectionsIso_unit (m : (G A).obj M) :
    let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
    (actualAffineModulePullbackSectionsIso f M).hom
      ((ModuleCat.extendRestrictScalarsAdj f.hom).unit.app ((G A).obj M) m) =
      ((G A).map (adj.unit.app M) ≫ (affinePushforwardGlobalSectionsIso f).hom.app
        ((P f).obj M)) m := by
  let N := (P f).obj M
  let S := (G A).obj M
  let d := (P f).map M.fromTildeΓ
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
  let adj₀ := tilde.adjunction (R := A)
  let adj₁ := tilde.adjunction (R := B)
  let adj₂ := ModuleCat.extendRestrictScalarsAdj f.hom
  let e := (affineAssociatedModuleBaseChangeIso f).app S
  have h := affineAssociatedModuleBaseChange_homEquiv f S N d
  have h₀ : (adj₀.comp adj).homEquiv S N d = (G A).map (adj.unit.app M) := by
    change adj₀.homEquiv S _ (adj.homEquiv (tilde S) N d) = _
    have hd : adj.homEquiv (tilde S) N d = M.fromTildeΓ ≫ adj.unit.app M := by
      rw [Adjunction.homEquiv_unit]
      exact (adj.unit.naturality M.fromTildeΓ).symm
    rw [hd, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit]
    exact congrArg (fun a => a ≫ (G A).map (adj.unit.app M))
      (adj₀.right_triangle_components M) |>.trans (Category.id_comp _)
  have h₁ : (adj₂.comp adj₁).homEquiv S N (e.inv ≫ d) =
      adj₂.unit.app S ≫ (ModuleCat.restrictScalars f.hom).map
        (actualAffineModulePullbackSectionsIso f M).hom := by
    change adj₂.homEquiv S _ (adj₁.homEquiv _ N (e.inv ≫ d)) = _
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
    rfl
  change (adj₀.comp adj).homEquiv S N d ≫ (affinePushforwardGlobalSectionsIso f).hom.app N =
    (adj₂.comp adj₁).homEquiv S N (e.inv ≫ d) at h
  rw [h₀,h₁] at h
  exact (ConcreteCategory.congr_hom h m).symm

end WP.AlgebraicGeometry.MarkedCurves

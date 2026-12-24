import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChange

/-! The canonical affine pullback comparison under its defining adjunction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

universe u
variable {A B : CommRingCat.{u}} (f : A ⟶ B)

/-- The global section comparison for an affine pushforward preserves
the underlying section on the preimage of the whole affine scheme. -/
theorem affinePushforwardGlobalSectionsIso_apply (M : (Spec B).Modules)
    (z : (moduleSpecΓFunctor (R := A)).obj ((Scheme.Modules.pushforward (Spec.map f)).obj M)) :
      (affinePushforwardGlobalSectionsIso f).hom.app M z = z := by
  rfl

/-- Transporting a morphism across the canonical affine pullback comparison
intertwines the two defining global-section adjunctions. -/
theorem affineAssociatedModuleBaseChange_homEquiv (M : ModuleCat A) (N : (Spec B).Modules)
    (g : (Scheme.Modules.pullback (Spec.map f)).obj (tilde M) ⟶ N) :
    let adj := (tilde.adjunction (R := A)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))
    let adj' := (ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := B))
    adj.homEquiv _ _ g ≫ (affinePushforwardGlobalSectionsIso f).hom.app N =
      adj'.homEquiv _ _ ((affineAssociatedModuleBaseChangeIso f).inv.app M ≫ g) := by
  let adj := (tilde.adjunction (R := A)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))
  let adj₀ := adj.ofNatIsoRight (affinePushforwardGlobalSectionsIso f)
  let adj' := (ModuleCat.extendRestrictScalarsAdj f.hom).comp (tilde.adjunction (R := B))
  let e := affineAssociatedModuleBaseChangeIso f
  change adj.homEquiv _ _ g ≫ (affinePushforwardGlobalSectionsIso f).hom.app N =
    adj'.homEquiv _ _ (e.inv.app M ≫ g)
  have h : adj₀.homEquiv _ _ (e.hom.app M) = adj'.unit.app M :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app adj₀ adj' M
  have hg : adj₀.homEquiv _ _ g =
      adj'.homEquiv _ _ (e.inv.app M ≫ g) := by
    calc
      _ = adj₀.homEquiv _ _ (e.hom.app M ≫ e.inv.app M ≫ g) := by rw [e.hom_inv_id_app_assoc]
      _ = adj₀.homEquiv _ _ (e.hom.app M) ≫
          (moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars f.hom).map (e.inv.app M ≫ g) :=
        adj₀.homEquiv_naturality_right _ _
      _ = _ := by rw [h, Adjunction.homEquiv_unit]
  exact (Adjunction.homEquiv_ofNatIsoRight_apply adj _ _).symm.trans hg

end WP.AlgebraicGeometry.MarkedCurves

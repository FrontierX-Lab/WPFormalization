import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenModuleChart

/-! The adjoint of a genuine affine-chart section map, read on the same
original open and its preimage. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ThreeChartLineSheaf WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {U : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
  (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback f).obj M ⟶ N)

private abbrev a := hU.isoSpec.hom
private abbrev b := hV.isoSpec.hom
private abbrev c := openChartMap f U
private abbrev ρ := Spec.map (f.app U)
private abbrev M₀ := M.restrict U.ι
private abbrev N₀ := N.restrict (f ⁻¹ᵁ U).ι
private abbrev Mₐ := actualAffineOpenChartModule hU M
private abbrev Nᵦ := actualAffineOpenChartModule hV N

private abbrev chartPullbackMorphism :
    (Scheme.Modules.pullback (c f (U := U))).obj (M₀ M) ⟶ N₀ f N :=
  (restrictPullbackIso f U).inv.app M ≫ (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map e

private abbrev chartPushforwardIso :
    Scheme.Modules.pushforward (c f (U := U)) ⋙ Scheme.Modules.pushforward (a hU) ≅
      Scheme.Modules.pushforward (b f hV) ⋙ Scheme.Modules.pushforward (ρ f (U := U)) :=
  Scheme.Modules.pushforwardComp _ _ ≪≫
    Scheme.Modules.pushforwardCongr (actualAffineOpenChart_triangle f hU hV) ≪≫
      (Scheme.Modules.pushforwardComp _ _).symm

private abbrev θ₀ : M₀ M ⟶ (Scheme.Modules.pushforward (c f (U := U))).obj (N₀ f N) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (c f (U := U))).homEquiv _ _
    (chartPullbackMorphism f M N e)

private abbrev θₐ : Mₐ hU M ⟶ (Scheme.Modules.pushforward (ρ f (U := U))).obj (Nᵦ f hV N) :=
  (Scheme.Modules.pushforward (a hU)).map (θ₀ f M N e) ≫ (chartPushforwardIso f hU hV).hom.app _

/-- Present the genuine module pullback on the two literal affine spectrum
charts. Its adjoint is the original restricted coefficient map. -/
def actualAffineOpenModuleChartAdjoint :
    (Scheme.Modules.pullback (ρ f (U := U))).obj (Mₐ hU M) ⟶ Nᵦ f hV N :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (ρ f (U := U))).homEquiv _ _).symm
    (θₐ f hU hV M N e)

instance [IsIso e] : IsIso (actualAffineOpenModuleChartAdjoint f hU hV M N e) := by
  let : IsIso (chartPullbackMorphism f (U := U) M N e) := by
    dsimp [chartPullbackMorphism]
    infer_instance
  exact actualModuleAdjoint_isIso_of_schemeIso (c f (U := U)) (ρ f (U := U))
    hU.isoSpec hV.isoSpec (actualAffineOpenChart_triangle f hU hV) _ _
    (chartPullbackMorphism f M N e)

private theorem topRestriction_self {Z : Scheme.{0}} (P : Z.Modules)
    (j : op (⊤ : Z.Opens) ⟶ op (⊤ : Z.Opens)) (x : Γ(P,⊤)) :
    P.presheaf.map j x = x := by
  have h : j = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  exact ConcreteCategory.congr_hom (P.presheaf.map_id (op (⊤ : Z.Opens))) x

private theorem pushforwardCompSquare_top {T₀ T₁ T₂ T₃ : Scheme.{0}}
    (c : T₀ ⟶ T₁) (a : T₁ ⟶ T₃) (b : T₀ ⟶ T₂) (r : T₂ ⟶ T₃)
    (comm : c ≫ a = b ≫ r) (P : T₀.Modules) (s : Γ(P, ⊤)) :
    (((Scheme.Modules.pushforwardComp c a ≪≫ Scheme.Modules.pushforwardCongr comm ≪≫
      (Scheme.Modules.pushforwardComp b r).symm).hom.app P).app ⊤) s = s := by
  simp only [Scheme.Modules.Hom.comp_app, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Category.comp_id, ConcreteCategory.comp_apply]
  change P.presheaf.map _ s = s
  exact topRestriction_self P _ s

set_option maxHeartbeats 720000 in
-- All section maps are evaluated at the original chart top.
/-- The affine chart adjunction reads the same original section on both
opens, including the order of the actual restriction maps. -/
theorem actualAffineOpenModuleChartAdjoint_top
    (s : (moduleSpecΓFunctor (R := Γ(X, U))).obj (Mₐ hU M)) :
    let adj := Scheme.Modules.pullbackPushforwardAdjunction (ρ f (U := U))
    let θ := adj.homEquiv _ _ (actualAffineOpenModuleChartAdjoint f hU hV M N e)
    actualAffineOpenChartSectionsEquiv hV N (θ.app ⊤ s) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N e).app U
        (actualAffineOpenChartSectionsEquiv hU M s) := by
  dsimp only
  let θ := (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N e
  have hθ : θ₀ f (U := U) M N e = restrictedCoefficient f U M N θ := by
    simpa only [θ, θ₀, chartPullbackMorphism, Equiv.symm_apply_apply] using
      restrictPullbackIso_adjunction f U M N θ
  have htop : (θₐ f hU hV M N e).app ⊤ s = (θ₀ f M N e).app ⊤ s := by
    simp only [θₐ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app]
    exact pushforwardCompSquare_top _ _ _ _ (actualAffineOpenChart_triangle f hU hV)
      (N₀ f N) _
  rw [actualAffineOpenModuleChartAdjoint, Equiv.apply_symm_apply, htop, hθ]
  exact restrictedCoefficient_top f M N θ U s

end WP.AlgebraicGeometry.MarkedCurves

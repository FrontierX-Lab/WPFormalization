import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafPullbackRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorMarkedIso

/-! Change the affine presentation of an actual module pullback while
retaining its genuine adjoint morphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.ThreeChartLineSheaf (leftAdjointUniq_homEquiv)

/-- Conjugating the right-adjoint arrow across two equivalences preserves
invertibility of its left adjoint. -/
theorem actualAdjoint_isIso_of_transport {S T X Y : Type*}
    [Category* S] [Category* T] [Category* X] [Category* Y]
    {A : S ⥤ Y} {A' : Y ⥤ S} {B : T ⥤ X} {B' : X ⥤ T}
    {L : Y ⥤ X} {R : X ⥤ Y} {P : S ⥤ T} {Q : T ⥤ S}
    (a : A ⊣ A') (b : B ⊣ B') (c : L ⊣ R) (d : P ⊣ Q)
    [A.IsEquivalence] [B'.IsEquivalence]
    (i : R ⋙ A' ≅ B' ⋙ Q) (M : Y) (N : X) (x : L.obj M ⟶ N) [IsIso x] :
    IsIso ((d.homEquiv (A'.obj M) (B'.obj N)).symm
      (A'.map (c.homEquiv M N x) ≫ i.hom.app N)) := by
  let t := L.map (a.counit.app M) ≫ x
  let j := ((a.comp c).ofNatIsoRight i).leftAdjointUniq (d.comp b)
  let s := j.inv.app (A'.obj M) ≫ t
  have h₀ : a.homEquiv (A'.obj M) M (a.counit.app M) = 𝟙 _ :=
    a.right_triangle_components M
  have h₁ : (a.comp c).homEquiv (A'.obj M) N t = A'.map (c.homEquiv M N x) := by
    simp only [Adjunction.comp_homEquiv]
    change a.homEquiv (A'.obj M) (R.obj N) (c.homEquiv _ _ t) = _
    rw [c.homEquiv_naturality_left, a.homEquiv_naturality_right]
    change a.homEquiv (A'.obj M) M (a.counit.app M) ≫ A'.map (c.homEquiv M N x) = _
    rw [h₀, Category.id_comp]
  have ht := leftAdjointUniq_homEquiv (a.comp c) (d.comp b) i (A'.obj M) N t
  simp only [Adjunction.comp_homEquiv] at ht
  change d.homEquiv (A'.obj M) (B'.obj N) (b.homEquiv _ _ s) =
      (a.homEquiv (A'.obj M) (R.obj N) (c.homEquiv _ _ t)) ≫ i.hom.app N at ht
  have h₂ : d.homEquiv (A'.obj M) (B'.obj N) (b.homEquiv _ _ s) =
      (a.comp c).homEquiv (A'.obj M) N t ≫ i.hom.app N := by
    rw [Adjunction.comp_homEquiv]
    exact ht
  rw [h₁, ← Equiv.eq_symm_apply] at h₂
  rw [← h₂, Adjunction.homEquiv_unit]
  let : IsIso t := by dsimp [t]; infer_instance
  let : IsIso s := by dsimp [s]; infer_instance
  infer_instance

/-- The genuine scheme-module pullback adjunction is compatible with
re-presenting both schemes by isomorphisms over the original square. -/
theorem actualModuleAdjoint_isIso_of_schemeIso {X Y S T : Scheme.{0}}
    (f : X ⟶ Y) (g : S ⟶ T) (a : Y ≅ T) (b : X ≅ S)
    (w : f ≫ a.hom = b.hom ≫ g) (M : Y.Modules) (N : X.Modules)
    (x : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso x] :
    let i := Scheme.Modules.pushforwardComp f a.hom ≪≫
      Scheme.Modules.pushforwardCongr w ≪≫ (Scheme.Modules.pushforwardComp b.hom g).symm
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
        ((Scheme.Modules.pushforward a.hom).obj M) ((Scheme.Modules.pushforward b.hom).obj N)).symm
      ((Scheme.Modules.pushforward a.hom).map
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N x) ≫ i.hom.app N)) := by
  let : (Scheme.Modules.pushforward a.hom).IsEquivalence :=
    (actualModulePushforwardEquiv a).isEquivalence_functor
  let : (Scheme.Modules.pushforward b.hom).IsEquivalence :=
    (actualModulePushforwardEquiv b).isEquivalence_functor
  let : (Scheme.Modules.pullback a.hom).IsEquivalence :=
    (Scheme.Modules.pullbackPushforwardAdjunction a.hom).isEquivalence_left_of_isEquivalence_right
  exact actualAdjoint_isIso_of_transport
    (Scheme.Modules.pullbackPushforwardAdjunction a.hom)
    (Scheme.Modules.pullbackPushforwardAdjunction b.hom)
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction g) _ M N x

end WP.AlgebraicGeometry.MarkedCurves

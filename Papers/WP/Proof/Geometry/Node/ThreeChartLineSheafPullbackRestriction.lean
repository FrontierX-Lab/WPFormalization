import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafCoefficientPullback
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Restricting the same adjoint comparison along an actual open preimage square. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ThreeChartLineSheaf
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

section Adjunction
variable {C D : Type*} [Category* C] [Category* D]
variable {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C}

/-- Adjoint uniqueness transports the actual hom-equivalence, not an arbitrary object iso. -/
lemma leftAdjointUniq_homEquiv (a : F₁ ⊣ G₁) (b : F₂ ⊣ G₂) (e : G₁ ≅ G₂)
    (M : C) (N : D) (t : F₁.obj M ⟶ N) :
    b.homEquiv M N
        ((Adjunction.leftAdjointUniq (a.ofNatIsoRight e) b).inv.app M ≫ t) =
      a.homEquiv M N t ≫ e.hom.app N := by
  rw [Adjunction.leftAdjointUniq_inv_app, b.homEquiv_naturality_right,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  exact (Adjunction.homEquiv_ofNatIsoRight_apply a e t)

end Adjunction

section CompositeAdjunction
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
variable {L : C ⥤ D} {R : D ⥤ C} {P : D ⥤ E} {Q : E ⥤ D}
variable {S : C ⥤ F} {T : F ⥤ C} {V : F ⥤ E} {Z : E ⥤ F}

/-- The abstract hom-equivalence calculation for one true open square. -/
lemma composite_restriction_homEquiv (a : L ⊣ R) (c : P ⊣ Q) (b : S ⊣ T) (d : V ⊣ Z)
    (e : Q ⋙ R ≅ Z ⋙ T) (M : C) (N : D) (θ : M ⟶ R.obj N) :
    d.homEquiv _ _
      ((Adjunction.leftAdjointUniq ((a.comp c).ofNatIsoRight e) (b.comp d)).inv.app M ≫
        P.map ((a.homEquiv M N).symm θ)) =
      (b.homEquiv _ _).symm (θ ≫ R.map (c.unit.app N) ≫ e.hom.app (P.obj N)) := by
  apply (b.homEquiv M (Z.obj (P.obj N))).injective
  have hk := leftAdjointUniq_homEquiv (a.comp c) (b.comp d) e M (P.obj N)
    (P.map ((a.homEquiv M N).symm θ))
  simp only [Adjunction.comp_homEquiv] at hk
  change b.homEquiv M (Z.obj (P.obj N))
      (d.homEquiv (S.obj M) (P.obj N)
        ((Adjunction.leftAdjointUniq ((a.comp c).ofNatIsoRight e) (b.comp d)).inv.app M ≫
          P.map ((a.homEquiv M N).symm θ))) =
    a.homEquiv M (Q.obj (P.obj N))
      (c.homEquiv (L.obj M) (P.obj N) (P.map ((a.homEquiv M N).symm θ))) ≫
        e.hom.app (P.obj N) at hk
  have hc : c.homEquiv (L.obj M) (P.obj N) (P.map ((a.homEquiv M N).symm θ)) =
      (a.homEquiv M N).symm θ ≫ c.unit.app N :=
    (c.unit.naturality ((a.homEquiv M N).symm θ)).symm
  have ha : a.homEquiv M (Q.obj (P.obj N))
      ((a.homEquiv M N).symm θ ≫ c.unit.app N) = θ ≫ R.map (c.unit.app N) := by
    rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply]
  rw [hc, ha] at hk
  simpa only [Category.assoc, Equiv.apply_symm_apply] using hk

end CompositeAdjunction

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

abbrev sourceOpen : X.Opens := f ⁻¹ᵁ U

def openChartMap : (sourceOpen f U).toScheme ⟶ U.toScheme := f.resLE _ _ le_rfl

@[reassoc] lemma openChartMap_triangle :
    openChartMap f U ≫ U.ι = (sourceOpen f U).ι ≫ f :=
  Scheme.Hom.resLE_comp_ι f le_rfl

/-- The actual pushforward square is canonically the same composite morphism. -/
def openPushforwardIso :
    Scheme.Modules.pushforward (sourceOpen f U).ι ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward (openChartMap f U) ⋙ Scheme.Modules.pushforward U.ι :=
  Scheme.Modules.pushforwardComp _ _ ≪≫
    Scheme.Modules.pushforwardCongr (openChartMap_triangle f U).symm ≪≫
      (Scheme.Modules.pushforwardComp _ _).symm

def restrictPullbackAdjunction :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (sourceOpen f U).ι ⊣
      Scheme.Modules.pushforward (sourceOpen f U).ι ⋙ Scheme.Modules.pushforward f :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.restrictAdjunction (sourceOpen f U).ι)

def chartPullbackAdjunction :
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (openChartMap f U) ⊣
      Scheme.Modules.pushforward (openChartMap f U) ⋙ Scheme.Modules.pushforward U.ι :=
  (Scheme.Modules.restrictAdjunction U.ι).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (openChartMap f U))

/-- The real restriction/pullback comparison is specified by the adjoint of the true square. -/
def restrictPullbackIso :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor (sourceOpen f U).ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.pullback (openChartMap f U) :=
  Adjunction.leftAdjointUniq
    ((restrictPullbackAdjunction f U).ofNatIsoRight (openPushforwardIso f U))
    (chartPullbackAdjunction f U)

variable (M : Y.Modules) (N : X.Modules)

/-- Restrict a genuine coefficient morphism by the ordinary open adjunction. -/
def restrictedCoefficient (θ : M ⟶ (Scheme.Modules.pushforward f).obj N) :
    M.restrict U.ι ⟶ (Scheme.Modules.pushforward (openChartMap f U)).obj
      (N.restrict (sourceOpen f U).ι) :=
  ((Scheme.Modules.restrictAdjunction U.ι).homEquiv _ _).symm
    (θ ≫ (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.restrictAdjunction (sourceOpen f U).ι).unit.app N) ≫
        (openPushforwardIso f U).hom.app (N.restrict (sourceOpen f U).ι))

/-- The restriction of the SAME global adjoint morphism has the stated chart adjoint. -/
theorem restrictPullbackIso_adjunction (θ : M ⟶ (Scheme.Modules.pushforward f).obj N) :
    (Scheme.Modules.pullbackPushforwardAdjunction (openChartMap f U)).homEquiv _ _
      ((restrictPullbackIso f U).inv.app M ≫
        (Scheme.Modules.restrictFunctor (sourceOpen f U).ι).map
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm θ)) =
      restrictedCoefficient f U M N θ := by
  exact composite_restriction_homEquiv
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.restrictAdjunction (sourceOpen f U).ι)
    (Scheme.Modules.restrictAdjunction U.ι)
    (Scheme.Modules.pullbackPushforwardAdjunction (openChartMap f U))
    (openPushforwardIso f U) M N θ

end WP.Geometry.ThreeChartLineSheaf

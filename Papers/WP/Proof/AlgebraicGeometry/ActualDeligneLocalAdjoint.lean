import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionImage
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameAdjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorMarkedIso

/-! Local sections transported by the actual pullback adjunction on any square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace Sections

variable {X Y Z : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {P : Z.Modules}
   (f : Y ⟶ X) (a : (Scheme.Modules.pullback f).obj M ⟶ N)
   (g : Z ⟶ Y) (b : (Scheme.Modules.pullback g).obj N ⟶ P)
   {U : X.Opens} {V : Y.Opens} {W : Z.Opens}

def send (k : V ≤ f ⁻¹ᵁ U) (x : Γ(M,U)) : Γ(N,V) :=
  N.val.map (homOfLE k).op
    ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) a).app U x)

/-- The map along two successive arrows on the nose. -/
def compose : (Scheme.Modules.pullback (g ≫ f)).obj M ⟶ P :=
  (Scheme.Modules.pullbackComp g f).inv.app M ≫ (Scheme.Modules.pullback g).map a ≫ b

private theorem direct (x : Γ(M,U)) :
    let r := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) a
    let t := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _) b
    (((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _)
      (compose f a g b)).app U x = t.app (f ⁻¹ᵁ U) (r.app U x) := by
  intro r t
  rw [compose, actualModulePullbackAdjoint_comp, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Category.assoc]
  change (r ≫ (Scheme.Modules.pushforward f).map t ≫
    (Scheme.Modules.pushforwardComp g f).hom.app P).app U x = _
  simp only [schemeHom_comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app]
  rfl

theorem send_comp (k : V ≤ f ⁻¹ᵁ U) (l : W ≤ g ⁻¹ᵁ V) (x : Γ(M,U)) :
    send g b l (send f a k x) =
      send (g ≫ f) (compose f a g b) (l.trans (g.preimage_mono k)) x := by
  let t := ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _) b
  let r := (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) a).app U x
  unfold send
  rw [direct]
  change P.val.map (homOfLE l).op (t.val.app (op V) (N.val.map (homOfLE k).op r)) = _
  rw [PresheafOfModules.naturality_apply t.val (homOfLE k).op r]
  exact (openModuleRestriction_trans P (g.preimage_mono k) l (t.app _ r)).symm

theorem congr {f' : Y ⟶ X} (he : f = f') (a' : (Scheme.Modules.pullback f').obj M ⟶ N)
    (ha : a = (Scheme.Modules.pullbackCongr he).hom.app M ≫ a')
    (k : V ≤ f ⁻¹ᵁ U) (k' : V ≤ f' ⁻¹ᵁ U) (x : Γ(M,U)) :
    send f a k x = send f' a' k' x := by
  subst f'
  subst a
  change send f (𝟙 _ ≫ a') k x = _
  rw [Category.id_comp]

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne

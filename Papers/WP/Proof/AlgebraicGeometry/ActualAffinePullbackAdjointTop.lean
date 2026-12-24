import Papers.WP.Proof.AlgebraicGeometry.ActualOpenFrameAdjoint
import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChange

/-! The actual composite pullback adjunct on global affine sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B : CommRingCat.{0}} {X : Scheme.{0}}
  (f : A ⟶ B) (g : Spec A ⟶ X)
  {M : X.Modules} {P : (Spec A).Modules} {N : (Spec B).Modules}

set_option maxHeartbeats 1600000 in
-- Take the literal component of the composite adjunction before reading top sections.
/-- The composite adjoint retains the successive original maps on
sections, with their actual preimage opens. -/
theorem actualAffinePullbackAdjoint_comp_app
    (a : (Scheme.Modules.pullback g).obj M ⟶ P)
    (b : (Scheme.Modules.pullback (Spec.map f)).obj P ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    let d := (Scheme.Modules.pullbackComp (Spec.map f) g).inv.app M ≫
      (Scheme.Modules.pullback (Spec.map f)).map a ≫ b
    let s := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M P a
    let t := (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv P N b
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f ≫ g)).homEquiv M N d).app U x =
      t.app (g ⁻¹ᵁ U) (s.app U x) := by
  intro d s t
  dsimp only [d]
  rw [actualModulePullbackAdjoint_comp (Spec.map f) g, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, Category.assoc]
  change (s ≫ (Scheme.Modules.pushforward g).map t ≫
    (Scheme.Modules.pushforwardComp (Spec.map f) g).hom.app N).app U x = _
  simp only [schemeHom_comp_apply, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app]
  rfl

private theorem affineAdjoint_transport_top {V : (Spec A).Opens} (e : V = ⊤)
    (t : P ⟶ (Scheme.Modules.pushforward (Spec.map f)).obj N) (x : Γ(P, V)) :
    N.presheaf.map (eqToHom (congrArg (fun W ↦ (Spec.map f) ⁻¹ᵁ W) e).symm).op (t.app V x) =
      (affinePushforwardGlobalSectionsIso f).hom.app N
        ((moduleSpecΓFunctor (R := A)).map t (P.presheaf.map (eqToHom e.symm).op x)) := by
  subst V
  simp only [eqToHom_refl, op_id]
  rw [N.presheaf.map_id, P.presheaf.map_id]
  rfl

set_option maxHeartbeats 1800000 in
-- Both actual charts have top preimage of the specified original open.
/-- On the whole affine source over an original open, the actual
composite adjoint evaluates by the successive top-section maps. -/
theorem actualAffinePullbackAdjoint_comp_top
    (a : (Scheme.Modules.pullback g).obj M ⟶ P)
    (b : (Scheme.Modules.pullback (Spec.map f)).obj P ⟶ N) (U : X.Opens)
    (e : g ⁻¹ᵁ U = ⊤) (x : Γ(M, U)) :
    let d := (Scheme.Modules.pullbackComp (Spec.map f) g).inv.app M ≫
      (Scheme.Modules.pullback (Spec.map f)).map a ≫ b
    let s := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M P a
    let t := (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).homEquiv P N b
    let h : (Spec.map f ≫ g) ⁻¹ᵁ U = ⊤ := congrArg (fun W ↦ (Spec.map f) ⁻¹ᵁ W) e
    N.presheaf.map (eqToHom h.symm).op
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f ≫ g)).homEquiv M N d).app U x) =
      (affinePushforwardGlobalSectionsIso f).hom.app N
        ((moduleSpecΓFunctor (R := A)).map t (P.presheaf.map (eqToHom e.symm).op (s.app U x))) := by
  intro d s t h
  rw [actualAffinePullbackAdjoint_comp_app f g a b U x]
  exact affineAdjoint_transport_top f e t (s.app U x)

end WP.AlgebraicGeometry.MarkedCurves

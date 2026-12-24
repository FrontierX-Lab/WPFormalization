import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSendExt
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCotangentOnChartSpan
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! A map out of a pulled back frame acts by the adjoint on the frame vector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Sections

variable {S T : Scheme.{0}} {M : S.Modules} {N : T.Modules}
    (t : T ⟶ S) (a : (Scheme.Modules.pullback t).obj M ⟶ N)
    (x : unit S ≅ M) (y : unit T ≅ N)

theorem send_top (z : Γ(M,⊤)) :
    send t a (U := ⊤) (V := ⊤) le_rfl z =
      (((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _) a).app ⊤ z :=
  openModuleRestriction_refl N _

theorem send_smul (r : Γ(S,⊤)) (z : Γ(M,⊤)) :
    send t a (U := ⊤) (V := ⊤) le_rfl (r • z) =
      t.appTop r • send t a (U := ⊤) (V := ⊤) le_rfl z := by
  rw [send_top, send_top]
  let u := ((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _) a
  exact map_smul (u.val.app (op ⊤)).hom r z

theorem send_generator :
    send t a (U := ⊤) (V := ⊤) le_rfl (x.hom.app ⊤ (1 : Γ(S,⊤))) =
      ((framePullback t x).hom ≫ a).app ⊤ (1 : Γ(T,⊤)) := by
  rw [send_top]
  let E := Scheme.Modules.pullbackPushforwardAdjunction t
  have h := unitAdjunction_coefficient t N (E.homEquiv _ _ ((Scheme.Modules.pullback t).map
    x.hom ≫ a))
  rw [Equiv.symm_apply_apply, CategoryTheory.Adjunction.homEquiv_naturality_left] at h
  have he := congrArg (fun b : unit S ⟶ (Scheme.Modules.pushforward t).obj N =>
    b.app ⊤ (1 : Γ(S,⊤))) h
  change ((WP.Geometry.GlobalConormal.unitPullbackIso t).inv ≫
    (Scheme.Modules.pullback t).map x.hom ≫ a).app ⊤ (t.app ⊤ (1 : Γ(S,⊤))) = _ at he
  rw [map_one, ← Category.assoc] at he
  exact he.symm

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne

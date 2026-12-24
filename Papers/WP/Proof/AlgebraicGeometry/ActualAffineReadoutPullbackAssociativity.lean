import Papers.WP.Proof.Geometry.ActualIntrinsicMatchingBaseChange

/-! Associativity of the actual affine chart readout through the
literal scheme inverse-image paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B C X : Scheme.{0}} (f : C ⟶ B) (g : B ⟶ A) (u : A ⟶ X)
  {k : C ⟶ A} (h : k = f ≫ g) {M : X.Modules} {N : A.Modules}
  (r : (Scheme.Modules.pullback u).obj M ≅ N)

set_option maxRecDepth 2250 in
set_option maxHeartbeats 2050000 in
-- Separate the two scheme pullback paths from the comparison of their coefficient modules.
/-- The original affine readout pastes through the exact inverse-image
path comparing a composite chart map with its two successive maps. -/
theorem actualAffineReadout_pullback_assoc :
    let h₀ := (congrArg (fun x ↦ x ≫ u) h).trans (Category.assoc _ _ _)
    (Scheme.Modules.pullbackCongr h₀).app M ≪≫
      ((Scheme.Modules.pullbackComp f (g ≫ u)).app M).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (((Scheme.Modules.pullbackComp g u).app M).symm ≪≫
        (Scheme.Modules.pullback g).mapIso r) =
    ((Scheme.Modules.pullbackComp k u).app M).symm ≪≫
      (Scheme.Modules.pullback k).mapIso r ≪≫
      (Scheme.Modules.pullbackCongr h).app N ≪≫ ((Scheme.Modules.pullbackComp f g).app N).symm := by
  let P := Scheme.Modules.pullback f
  let Q := Scheme.Modules.pullback g
  let Q₀ := Scheme.Modules.pullback (f ≫ g)
  let K := Scheme.Modules.pullback k
  let h₀ := (congrArg (fun x ↦ x ≫ u) h).trans (Category.assoc _ _ _)
  let I₁ := (Scheme.Modules.pullbackComp f (g ≫ u)).app M
  let I₂ := P.mapIso ((Scheme.Modules.pullbackComp g u).app M)
  let I₃ := (Scheme.Modules.pullbackComp f g).app ((Scheme.Modules.pullback u).obj M)
  let I₄ := (Scheme.Modules.pullbackComp (f ≫ g) u).app M
  let I₅ := (Scheme.Modules.pullbackComp k u).app M
  let E := Scheme.Modules.pullbackCongr h₀
  let F := Scheme.Modules.pullbackCongr h
  let J := (Scheme.Modules.pullbackComp f g).app N
  have hPair : I₂ ≪≫ I₁ = I₃ ≪≫ I₄ := by
    apply Iso.ext
    exact pullbackComp_assoc f g u M
  have hInv : I₁.symm ≪≫ I₂.symm = I₄.symm ≪≫ I₃.symm := congrArg Iso.symm hPair
  have hCongr : E.app M ≪≫ I₄.symm = I₅.symm ≪≫ F.app ((Scheme.Modules.pullback u).obj M) := by
    apply Iso.ext
    apply (cancel_epi I₅.hom).1
    apply (cancel_mono I₄.hom).1
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc (obj := C.Modules), Iso.inv_hom_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
    exact (pullbackComp_congr_left h u M).symm
  have hNat : I₃.symm ≪≫ P.mapIso (Q.mapIso r) = Q₀.mapIso r ≪≫ J.symm := by
    apply Iso.ext
    exact ((Scheme.Modules.pullbackComp f g).inv.naturality r.hom).symm
  have hTr : F.app ((Scheme.Modules.pullback u).obj M) ≪≫ Q₀.mapIso r =
      K.mapIso r ≪≫ F.app N := by
    apply Iso.ext
    exact (F.hom.naturality r.hom).symm
  change E.app M ≪≫ I₁.symm ≪≫ P.mapIso (((Scheme.Modules.pullbackComp g u).app M).symm ≪≫
    Q.mapIso r) = I₅.symm ≪≫ K.mapIso r ≪≫ F.app N ≪≫ J.symm
  calc
    _ = E.app M ≪≫ (I₁.symm ≪≫ I₂.symm) ≪≫ P.mapIso (Q.mapIso r) := by
      rw [P.mapIso_trans]
      rfl
    _ = E.app M ≪≫ (I₄.symm ≪≫ I₃.symm) ≪≫ P.mapIso (Q.mapIso r) :=
      congrArg (fun a ↦ E.app M ≪≫ a ≪≫ P.mapIso (Q.mapIso r)) hInv
    _ = (E.app M ≪≫ I₄.symm) ≪≫ (I₃.symm ≪≫ P.mapIso (Q.mapIso r)) := by
      simp only [Iso.trans_assoc]
    _ = (I₅.symm ≪≫ F.app ((Scheme.Modules.pullback u).obj M)) ≪≫ (Q₀.mapIso r ≪≫ J.symm) :=
      congrArg₂ (· ≪≫ ·) hCongr hNat
    _ = I₅.symm ≪≫ (F.app ((Scheme.Modules.pullback u).obj M) ≪≫ Q₀.mapIso r) ≪≫ J.symm := by
      simp only [Iso.trans_assoc]
    _ = I₅.symm ≪≫ (K.mapIso r ≪≫ F.app N) ≪≫ J.symm :=
      congrArg (fun a ↦ I₅.symm ≪≫ a ≪≫ J.symm) hTr
    _ = _ := by simp only [Iso.trans_assoc]

end WP.AlgebraicGeometry.MarkedCurves

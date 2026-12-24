import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Detecting small fibres using only geometric tests lying over a specified point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Equality on geometric points above one base point gives subsingleton fibres there. -/
theorem actualRelativePointGeometricInjectivity {X Y S : Scheme.{0}}
    (c : X ⟶ Y) (q : Y ⟶ S) (s : S)
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (a b : Spec (CommRingCat.of K) ⟶ X),
      q (c (a (IsLocalRing.closedPoint K))) = s → a ≫ c = b ≫ c → a = b)
    (y : Y) (hy : q y = s) : (c ⁻¹' {y}).Subsingleton := by
  intro x hx x' hx'
  change c x = y at hx
  change c x' = y at hx'
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := c) (g := c) x x' (hx.trans hx'.symm)
  let W := pullback c c
  let k := W.residueField z
  let K := AlgebraicClosure k
  let t := IsLocalRing.closedPoint K
  let u := Spec.algebraMap k K ≫ W.fromSpecResidueField z
  have hu : u t = z := W.fromSpecResidueField_apply z (Spec.algebraMap k K t)
  let a := u ≫ pullback.fst c c
  let b := u ≫ pullback.snd c c
  have ha : a t = x := (congrArg (pullback.fst c c) hu).trans hz
  have hb : b t = x' := (congrArg (pullback.snd c c) hu).trans hz'
  have e : a = b := by
    apply H K a b
    · exact (congrArg q ((congrArg c ha).trans hx)).trans hy
    · exact (Category.assoc _ _ _).trans
        ((congrArg (u ≫ ·) (pullback.condition (f := c) (g := c))).trans
          (Category.assoc _ _ _).symm)
  exact ha.symm.trans ((congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f t) e).trans hb)

end WP.AlgebraicGeometry.MarkedCurves

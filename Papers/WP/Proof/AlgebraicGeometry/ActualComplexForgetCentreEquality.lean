import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDifferentialOrder

/-! Identifying an omitted point from its underlying point of the curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


open WP.AlgebraicGeometry.CurveGenus SignedDegree

theorem affine_eq {Y : Scheme.{0}} [IsAffine Y] (q : Y ⟶ k) {s t : Point Y}
    (hs : s ≫ q = 𝟙 _) (ht : t ≫ q = 𝟙 _)
    (h : s (IsLocalRing.closedPoint ℂ) = t (IsLocalRing.closedPoint ℂ)) :
    s = t := by
  apply eval_injective
  apply RingHom.ext
  intro a
  let b := a - complexGroundScalar q (complexPointEval t a)
  have hz : complexPointEval t b = 0 := by
    unfold b
    rw [map_sub,complexPointEval_scalar ht,sub_self]
  have he : complexPointEval s b = 0 := by
    have step (u : Point Y) : (complexPointEval u b ≠ 0) ↔
        u (IsLocalRing.closedPoint ℂ) ∈ Y.basicOpen b := by
      rw [Deligne.Split.open_point]
      have he : (u.app ⊤ b ≠ 0) ↔ (u.appTop b ≠ 0) := by rfl
      rw [he]
      change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.appTop b) ≠ 0) ↔ _
      let f := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      exact not_congr (map_eq_zero_iff f.hom (by
        intro x y hxy
        let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
        have hx (r) : e.inv (e.hom r) = r := ConcreteCategory.congr_hom e.hom_inv_id r
        exact (hx x).symm.trans ((congrArg (fun z => e.inv z) hxy).trans (hx y))))
    by_contra hn
    exact (step t).mpr (h ▸ (step s).mp hn) hz
  unfold b at he
  rw [map_sub,complexPointEval_scalar hs,sub_eq_zero] at he
  exact he

variable {w : X} (T : Parameter p V w)

theorem center_eq (h : D.point 0 (IsLocalRing.closedPoint ℂ) = w) :
    D.point 0 = T.s := by
  let _ : IsAffine T.W := T.affine
  have hd : Set.range (D.point 0) ⊆ Set.range T.W.ι := by
    rw [T.W.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ),h]
    exact T.mem
  have hs : Set.range T.s ⊆ Set.range T.W.ι := by
    rw [T.W.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ),T.point]
    exact T.mem
  let a := IsOpenImmersion.lift T.W.ι (D.point 0) hd
  let b := IsOpenImmersion.lift T.W.ι T.s hs
  have ha : a ≫ T.W.ι = D.point 0 := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ T.W.ι = T.s := IsOpenImmersion.lift_fac _ _ _
  have he : a = b := by
    apply affine_eq (T.W.ι ≫ p)
    · rw [← Category.assoc,ha,D.ground_eq (mem_closedBall_self D.pos.le)]
    · rw [← Category.assoc,hb,T.base]
    apply Subtype.ext
    change (a ≫ T.W.ι) (IsLocalRing.closedPoint ℂ) = (b ≫ T.W.ι) (IsLocalRing.closedPoint ℂ)
    rw [ha,hb,h,T.point]
  rw [← ha,he,hb]

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularPoint

/-! Regularity of the moving point does not depend on the chart of its source. -/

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

open SmoothingDensity

namespace Projection

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "p₀" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family (F.onIndex i))))

open Fibre

theorem regular_from_target {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (h : SmoothAt C.prestable.projection ((F.fixed i hz u).point o)) :
    F.regularPoint i z hz := by
  have he : (F.fixed i hz u).point ≫ u.iso.inv = (F.fixed i hz (𝟙 _)).point := by
    let B := F.fixed i hz (𝟙 _)
    change (B.source.prestable.marks 0 ≫ B.c ≫
      (F.contracted i hz).iso.hom ≫ u.iso.hom) ≫ u.iso.inv =
      B.source.prestable.marks 0 ≫ B.c ≫ (F.contracted i hz).iso.hom ≫ 𝟙 _
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  obtain ⟨U,j,hj,a,ha,hs⟩ := h
  refine ⟨U,j ≫ u.iso.inv,inferInstance,a,?_,?_⟩
  · rw [Scheme.Hom.comp_apply,ha,← he]
    rfl
  rw [Category.assoc,show u.iso.inv ≫ _ = C.prestable.projection from (Groupoid.inv u).hom_over]
  exact hs

theorem regular_transfer {j : Index Z} {z w : Model e}
    (hz : z ∈ (Q i).coordinates.domain) (hw : w ∈ (Q j).coordinates.domain)
    (a : Q.curve i z ⟶ Q.curve j w) (h : F.regularPoint j w hw) :
    F.regularPoint i z hz := by
  let B := F.fixed j hw (𝟙 _)
  let _ := reduced_piece Q i
  obtain ⟨t,ht⟩ := B.reindex (Q.family i) ((Q i).coordinates.point z)
    ((Q i).coordinates.ground_eq hz) a
  let u := (F.contracted i hz).symm ≫ t
  have he : F.contracted i hz ≫ u = t := by
    change _ ≫ Groupoid.inv _ ≫ _ = _
    simp
  apply F.regular_from_target i hz u
  unfold fixed
  rw [he,ht]
  exact h

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

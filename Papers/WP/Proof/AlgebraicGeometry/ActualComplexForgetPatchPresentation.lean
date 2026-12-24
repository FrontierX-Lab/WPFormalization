import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphNumber
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshPresentation

/-! The actual cotangent scalar is algebraic around each chosen centre. -/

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


namespace Patch

open Vertical Deligne.Adjunction Metric
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (D : Patch F C)


set_option maxHeartbeats 1250000 in
-- Work on the comparison fibre and cut it down to an affine containing the centre.
theorem presentation (r : C.prestable.curve)
    (h : ⊤ ≤ D.disk.point 0 ⁻¹ᵁ ((atlas C) r).originalOpen) : Nonempty (D.Presentation r) := by
  let L := (F D.i).chart.span
  let l := L.right
  let p := (P (F.onIndex D.i)).coordinates.point D.x
  let m := pullback.fst l p
  let b := pullback.snd l p
  let _ := reduced_piece Q D.i
  have h₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  have hz := D.lands 0
  have hx := D.projects 0 h₀
  have he : (F D.i).point (D.a 0) ≫ l = 𝟙 _ ≫ p := by
    rw [Category.id_comp,(F D.i).right _ hz,show (F D.i).map (D.a 0) = D.x from hx]
    rfl
  let a := pullback.lift _ _ he
  have ha : a ≫ m = _ := pullback.lift_fst _ _ _
  have hb : a ≫ b = 𝟙 _ := pullback.lift_snd _ _ _
  obtain ⟨G⟩ := graph F D.i D.u m b (pullback.condition (f := l) (g := p))
  have hc : (overPoint F D.i D.u hz hx).point = D.disk.point 0 := D.position 0 h₀
  obtain ⟨R,_,w,y,J,hw,hy,H,hK⟩ := G.affine hz hx a ha hb _ (hc.symm ▸ h)
  have hm : (w ≫ m) ≫ l = (w ≫ b) ≫ p := by
    rw [Category.assoc,Category.assoc,show m ≫ l = b ≫ p from pullback.condition]
  have hv : pullback.lift _ _ hm = w := by
    apply pullback.hom_ext <;> simp only [pullback.lift_fst,pullback.lift_snd] <;> rfl
  have hi : IsOpenImmersion (pullback.lift _ _ hm) := hv.symm ▸ hw
  refine ⟨⟨R,w ≫ m,w ≫ b,J.coeff H r hK,hm,y,?_,?_,?_,?_⟩⟩
  · rw [← Category.assoc,hy,ha]
  · rw [← Category.assoc,hy,hb]
  · exact fun v => J.coeff_zero H r hK v
  intro z t ht ht' ht''
  have hp := J.centre (D.lands z) (D.projects z ht) t ht' ht''
  have hf : ⊤ ≤ (overPoint F D.i D.u (D.lands z) (D.projects z ht)).point ⁻¹ᵁ
      ((atlas C) r).originalOpen := by
    rw [← hp]
    exact fun x _ => hK (Set.mem_univ (t x))
  rw [D.scalar_eq r z (D.projects z ht) hf]
  exact J.coeff_number H r hK (D.lands z) (D.projects z ht) t ht' ht'' hf

end Patch


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

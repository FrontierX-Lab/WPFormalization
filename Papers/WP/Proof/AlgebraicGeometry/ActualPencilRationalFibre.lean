import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMarkedProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFamilyOpenConditions

/-! At a rational parameter the given fibre really is the residue fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

open IsLocalRing WP.Geometry.Prestable
variable {K : Type} [Field K] {q : Y ⟶ Spec (CommRingCat.of K)}
    {b : Spec (CommRingCat.of K) ⟶ S} {v : Y ⟶ X}
    (u : S ⟶ Spec (CommRingCat.of K)) (hb : b ≫ u = 𝟙 _)
    (hv : IsPullback v q p b)

include hb in
theorem rationalBase :
    ∃ e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (b (closedPoint K))),
      e.hom ≫ S.fromSpecResidueField (b (closedPoint K)) = b := by
  let s := b (closedPoint K)
  let g := S.descResidueField (Scheme.stalkClosedPointTo b)
  let a := Spec.map g
  let j := S.fromSpecResidueField s ≫ u
  have e : a ≫ S.fromSpecResidueField s = b := (Scheme.SpecToEquivOfField K S).left_inv b
  have h : a ≫ j = 𝟙 _ := by rw [show j = _ from rfl, ← Category.assoc, e, hb]
  have h' : j ≫ a = 𝟙 _ := by
    let l := Spec.preimage j
    have hl : Spec.map l = j := Spec.map_preimage j
    have hg : l ≫ g = 𝟙 _ := by
      apply Spec.map_inj.mp
      rw [Spec.map_comp, hl, Spec.map_id]
      exact h
    have hlg : g ≫ l = 𝟙 _ := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      apply g.hom.injective
      exact congrArg (fun z => z (g.hom x))
        (show (l ≫ g).hom = (𝟙 _ : CommRingCat.of K ⟶ _).hom from congrArg _ hg)
    rw [← hl, show a = Spec.map g from rfl, ← Spec.map_comp, hlg, Spec.map_id]
  exact ⟨⟨a,j,h,h'⟩, e⟩

include hb hv in
theorem rationalFibre :
    ∃ (e : Spec (CommRingCat.of K) ≅ Spec (S.residueField (b (closedPoint K))))
      (a : Y ≅ p.fiber (b (closedPoint K))),
      a.hom ≫ p.fiberι (b (closedPoint K)) = v ∧
      a.hom ≫ p.fiberToSpecResidueField (b (closedPoint K)) = q ≫ e.hom := by
  let s := b (closedPoint K)
  obtain ⟨e, he⟩ := rationalBase u hb
  have h : IsPullback v (q ≫ e.hom) p (S.fromSpecResidueField s) :=
    hv.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp)
      (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm)
  exact ⟨e, h.isoPullback, h.isoPullback_hom_fst, h.isoPullback_hom_snd⟩


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

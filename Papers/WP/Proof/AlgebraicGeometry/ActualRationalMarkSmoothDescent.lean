import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalFieldFibreDescent

/-! Smooth original marked points can be recovered through an actual
algebraic residue-field pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem smooth_restrict_locus {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] : Smooth (f.smoothLocus.ι ≫ f) := by
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  ext z
  exact ⟨fun _ => trivial, fun _ => z.property⟩

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
variable {X Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of L)}
  {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}

/-- The original rational section is smooth at its point when its
actual algebraic pullback is smooth at the lifted rational point. -/
theorem rationalPoint_stalk_formallySmooth_of_algebraicFieldPullback
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation q]
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _) (y : Y)
    (hy : g y = s (IsLocalRing.closedPoint K)) (h : (p.stalkMap y).hom.FormallySmooth) :
    (q.stalkMap (s (IsLocalRing.closedPoint K))).hom.FormallySmooth := by
  let U := p.smoothLocus
  have hyU : y ∈ U := h
  have hc : IsClosed (g '' (U : Set Y)ᶜ) :=
    actual_algebraicFieldPullback_isClosedMap H _ U.2.isClosed_compl
  let V : X.Opens := ⟨(g '' (U : Set Y)ᶜ)ᶜ, hc.isOpen_compl⟩
  have hx : s (IsLocalRing.closedPoint K) ∈ V := by
    rintro ⟨w, hw, hwG⟩
    let he := actual_fieldPullback_eq_rational_point_iff (algebraMap K L) H s hs
    have hwy : w = y := ((he w).mp hwG).trans ((he y).mp hy).symm
    exact hw (hwy.symm ▸ hyU)
  let W := g ⁻¹ᵁ V
  have hW : W ≤ U := by
    intro w hw
    by_contra hNot
    exact hw ⟨w, hNot, rfl⟩
  let j : (↑W : Scheme) ⟶ (↑U : Scheme) := Y.homOfLE hW
  let _ : IsOpenImmersion j := inferInstance
  let _ : Smooth (U.ι ≫ p) := smooth_restrict_locus p
  have hUp : Smooth (W.ι ≫ p) := by
    have he : j ≫ U.ι = W.ι := by simp [j]
    rw [← he, Category.assoc]
    infer_instance
  have hBase : Smooth (V.ι ≫ q) := smooth_of_actual_fieldPullback (algebraMap K L)
    ((isPullback_morphismRestrict g V).paste_vert H) hUp
  let _ : Smooth (V.ι ≫ q) := hBase
  have hZ : (V.ι ≫ q).stalkMap ⟨s (IsLocalRing.closedPoint K), hx⟩ |>.hom.FormallySmooth := by
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    exact trivial
  rwa [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp,
    RingHom.FormallySmooth.respectsIso.cancel_right_isIso] at hZ

end WP.AlgebraicGeometry.MarkedCurves

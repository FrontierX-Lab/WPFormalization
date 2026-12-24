import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedExactness
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleAffineEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalWholeAffineMarkLine

/-! Read the same marked value in a smaller affine chart after scalar change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

namespace Valuation

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}

private theorem appLE_eq_of_morphism_eq {Z W : Scheme.{0}} {a b : Z ⟶ W}
    (hab : a = b) (U : W.Opens) (V : Z.Opens) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
    a.appLE U V ha = b.appLE U V hb := by
  subst b
  rfl

variable (f : Y ⟶ X) (s : Spec (CommRingCat.of R) ⟶ X) (t : Spec (CommRingCat.of K) ⟶ Y)

theorem evaluation_square
    (hPoint : t ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)
    (U : X.Opens) (hs : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ s ⁻¹ᵁ U)
    (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U)
    (ht : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ t ⁻¹ᵁ V) :
    (actualMarkedOpenEvaluation t V ht).comp (f.appLE U V hV).hom =
      (algebraMap R K).comp (actualMarkedOpenEvaluation s U hs) := by
  let u := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hSquare : f.appLE U V hV ≫ t.appLE V ⊤ ht = s.appLE U ⊤ hs ≫ u.appTop := by
    have hLeft := Scheme.Hom.appLE_comp_appLE t f U V ⊤ hV ht
    have hTop : u.appLE ⊤ ⊤ (by simp) = u.appTop := Scheme.Hom.appLE_eq_app u
    have hRight := Scheme.Hom.appLE_comp_appLE u s U ⊤ ⊤ hs (by simp)
    rw [hTop] at hRight
    exact hLeft.trans ((appLE_eq_of_morphism_eq hPoint U ⊤ _ _).trans hRight.symm)
  apply RingHom.ext
  intro a
  change ((f.appLE U V hV ≫ t.appLE V ⊤ ht) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom) a =
    ((s.appLE U ⊤ hs ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) ≫
      CommRingCat.ofHom (algebraMap R K)) a
  rw [hSquare, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]


theorem evaluation_divides [IsClosedImmersion s] [IsClosedImmersion t]
    (hPoint : t ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)
    (hRK : Function.Injective (algebraMap R K))
    (U : X.affineOpens) (hs : s ⁻¹ᵁ U.val = ⊤)
    (V : Y.affineOpens) (hV : V.val ≤ f ⁻¹ᵁ U.val) (ht : t ⁻¹ᵁ V.val = ⊤)
    (a : Γ(X,U.val)) (b : Γ(Y,V.val))
    (ha : s.ker.ideal U = Ideal.span {a}) (hb : t.ker.ideal V = Ideal.span {b}) :
    ∀ z, b ∣ f.appLE U.val V.val hV z → a ∣ z := by
  have es : s.ker.ideal U = RingHom.ker (actualMarkedOpenEvaluation s U.val hs.ge) :=
    actualMarkedOpenEvaluation_kernel s U hs
  have et : t.ker.ideal V = RingHom.ker (actualMarkedOpenEvaluation t V.val ht.ge) :=
    actualMarkedOpenEvaluation_kernel t V ht
  intro z hz
  rw [← Ideal.mem_span_singleton, ← ha, es,
    RingHom.mem_ker]
  rw [← Ideal.mem_span_singleton, ← hb, et,
    RingHom.mem_ker] at hz
  apply hRK
  rw [map_zero]
  exact (RingHom.congr_fun (evaluation_square f s t hPoint U.val hs.ge V.val hV ht.ge) z).symm.trans
    hz

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetChartChange

/-! Comparing the true pulled-back frames of a line trivialized on a marked section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M : X.Modules} {ι : Type}
    (O : ι → X.Opens) (F : Frames M O) {i j : ι} {U V W : X.Opens}
    (hO : iSup O = ⊤) {R : Type} [CommRing R]
    (s : Spec (CommRingCat.of R) ⟶ X)
    (b : (Scheme.Modules.pullback s).obj M ≅
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf)

local notation "res" => openCoefficientRestriction

local notation "Y" => Spec (CommRingCat.of R)

theorem evaluation_restrict (h : ⊤ ≤ s ⁻¹ᵁ U) (k : U ≤ V) (x : Γ(X,V)) :
    actualMarkedOpenEvaluation s U h (res k x) =
      actualMarkedOpenEvaluation s V (h.trans (s.preimage_mono k)) x := by
  change (s.appLE U ⊤ h ≫ (Scheme.ΓSpecIso _).hom) (X.presheaf.map (homOfLE k).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE]
  rfl

private theorem one_isUnit {D : Type} [CommRing D] (e : D ≃ₗ[D] D) : IsUnit (e 1) := by
  apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
  have he : (e 1 * ·) = e := by
    funext x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [he]
  exact e.bijective

def markScale (hi : ⊤ ≤ s ⁻¹ᵁ O i) : Rˣ :=
  let f : Γ(Y,⊤) ≃ₗ[Γ(Y,⊤)] Γ(Y,⊤) :=
    actualOpenFrameSections (actualRankOneFrame_pullback O F s b hO i) hi
  ((one_isUnit f).map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom).unit

theorem markScale_change (hi : W ≤ O i) (hj : W ≤ O j) (h : ⊤ ≤ s ⁻¹ᵁ W) :
    markScale O F hO s b (h.trans (s.preimage_mono hi)) =
      Units.map (actualMarkedOpenEvaluation s W h).toMonoidHom (transition O F hi hj) *
        markScale O F hO s b (h.trans (s.preimage_mono hj)) := by
  let a := actualRankOneFrame_pullback O F s b hO
  let T := fun i => s ⁻¹ᵁ O i
  let k := h.trans (s.preimage_mono hi)
  let l := h.trans (s.preimage_mono hj)
  let r := actualOpenFrameTransition O F i j
  have ht : (actualOpenFrameTransition T a i j : Γ(Y,T i ⊓ T j)) =
      s.app (O i ⊓ O j) r :=
    congrFun (congrFun (actualRankOneFrame_pullback_transition O F s b hO) i) j
  have he := actualOpenFrameTransition_sections T a k l (1 : Γ(Y,⊤))
  rw [ht] at he
  apply Units.ext
  let f := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
  change f (actualOpenFrameSections (a i) k (1 : Γ(Y,⊤))) =
    actualMarkedOpenEvaluation s W h (res (le_inf hi hj) r) *
      f (actualOpenFrameSections (a j) l (1 : Γ(Y,⊤)))
  rw [he, map_mul, evaluation_restrict]
  rfl

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne

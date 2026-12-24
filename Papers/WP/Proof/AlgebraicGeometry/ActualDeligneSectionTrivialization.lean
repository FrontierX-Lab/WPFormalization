import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameCoefficient

/-! Evaluating an actual line frame along a full section. -/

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
    {N : (Spec (CommRingCat.of R)).Modules} (b : (Scheme.Modules.pullback s).obj M ≅ N)

local notation "res" => openCoefficientRestriction

local notation "Y" => Spec (CommRingCat.of R)

def along (hi : ⊤ ≤ s ⁻¹ᵁ O i) : Γ(N,⊤) ≃ₗ[Γ(Y,⊤)] Γ(Y,⊤) :=
  actualOpenFrameSections (actualRankOneFrame_pullback O F s b hO i) hi

def evaluate (hi : ⊤ ≤ s ⁻¹ᵁ O i) : Γ(N,⊤) ≃ R :=
  (along O F hO s b hi).toEquiv.trans
    (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toEquiv

theorem evaluate_change (hi : W ≤ O i) (hj : W ≤ O j) (h : ⊤ ≤ s ⁻¹ᵁ W) (z : Γ(N,⊤)) :
    evaluate O F hO s b (h.trans (s.preimage_mono hi)) z =
      actualMarkedOpenEvaluation s W h (transition O F hi hj) *
        evaluate O F hO s b (h.trans (s.preimage_mono hj)) z := by
  let a := actualRankOneFrame_pullback O F s b hO
  let T := fun i => s ⁻¹ᵁ O i
  let k := h.trans (s.preimage_mono hi)
  let l := h.trans (s.preimage_mono hj)
  let r := actualOpenFrameTransition O F i j
  have ht : (actualOpenFrameTransition T a i j : Γ(Y,T i ⊓ T j)) =
      s.app (O i ⊓ O j) r :=
    congrFun (congrFun (actualRankOneFrame_pullback_transition O F s b hO) i) j
  have he := actualOpenFrameTransition_sections T a k l z
  rw [ht] at he
  let f := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
  change f (actualOpenFrameSections (a i) k z) =
    actualMarkedOpenEvaluation s W h (res (le_inf hi hj) r) *
      f (actualOpenFrameSections (a j) l z)
  rw [he, map_mul, evaluation_restrict]
  rfl

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne

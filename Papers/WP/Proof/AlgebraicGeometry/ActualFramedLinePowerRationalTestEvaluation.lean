import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLinePowerClosedTestLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameEvaluation

/-! A global lifted section on an original rational test takes its literal
frame value under the exact rational-coefficient evaluation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev r {V W : X.Opens} (h : W ≤ V) := openCoefficientRestriction (X := X) h

set_option maxHeartbeats 1650000 in
-- Read the actual evaluation using the frame on the whole rational test.
/-- Global surjectivity onto the original rational test implies surjectivity
of its literal field-valued framed evaluation. -/
theorem actualFramedLinePower_rationalFrameEvaluation_surjective
    (p : Spec (CommRingCat.of K) ⟶ X) {i : ι}
    (hi : ⊤ ≤ p ⁻¹ᵁ ((⊤ : X.Opens) ⊓ O i)) (d : ℕ)
    (hD : ∀ j, r (show O j ≤ O j ⊓ O j from le_inf le_rfl le_rfl) (u j j ^ d) = 1)
    (hC : ∀ j k l, let V := O j ⊓ (O k ⊓ O l)
      r (show V ≤ O j ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (u j k ^ d) *
        r (show V ≤ O k ⊓ O l from inf_le_right) (u k l ^ d) =
      r (show V ≤ O j ⊓ O l from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (u j l ^ d))
    (hEval : Function.Surjective (actualFramedLinePower_pullbackOpen O u p d ⊤)) :
    Function.Surjective (actualLinePowerRationalFrameEvaluation O u p hi (d := d)) := by
  let Y := Spec (CommRingCat.of K)
  let V : Y.Opens := p ⁻¹ᵁ (⊤ : X.Opens)
  let a : V ≤ p ⁻¹ᵁ O i := le_top.trans (hi.trans (p.preimage_mono inf_le_right))
  let uₚ := actualZariskiGluedLine_restrictTransition O (fun j k => u j k ^ d) p
  let E := actualZariskiGluedLine_sectionFrame (fun j => p ⁻¹ᵁ O j) uₚ
    (actualZariskiGluedLine_pullbackTransition_diag O (fun j k => u j k ^ d) hD p)
    (actualZariskiGluedLine_pullbackTransition_cocycle O (fun j k => u j k ^ d) hC p) a
  let k : (⊤ : Y.Opens) ≤ V := by simp only [V, Scheme.Hom.preimage_top, le_refl]
  let l : V ≤ (⊤ : Y.Opens) := le_top
  let ρ := openCoefficientRestriction (X := Y) k
  intro c
  let b := (Scheme.ΓSpecIso (CommRingCat.of K)).inv c
  let b₀ : Γ(Y, V) := openCoefficientRestriction l b
  have hb : ρ b₀ = b := by
    change openCoefficientRestriction k (openCoefficientRestriction l b) = b
    rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans,
      openCoefficientRestriction_refl, RingHom.id_apply]
  obtain ⟨s, hs⟩ := hEval (E.symm b₀)
  have hRead : E (actualFramedLinePower_pullbackOpen O u p d ⊤ s) = b₀ :=
    (congrArg E hs).trans (E.apply_symm_apply b₀)
  have hCoeff : p.appLE ((⊤ : X.Opens) ⊓ O i) ⊤ hi (s.val i) = b := by
    have h := congrArg ρ hRead
    change ρ (openCoefficientRestriction (le_inf le_rfl a)
      (p.app ((⊤ : X.Opens) ⊓ O i) (s.val i))) = ρ b₀ at h
    rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans, hb] at h
    exact h
  refine ⟨s, ?_⟩
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (p.appLE ((⊤ : X.Opens) ⊓ O i) ⊤ hi (s.val i)) = c
  rw [hCoeff]
  exact (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id_apply c

end WP.AlgebraicGeometry.MarkedCurves

import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameEvaluation

/-! Exact rational frame evaluations are natural under true pullback
and change by the original transition unit in any other frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev W (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev ev (p : Spec (CommRingCat.of K) ⟶ X) {U : X.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ U) :=
  p.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom

private theorem ringEvaluation_restrict (p : Spec (CommRingCat.of K) ⟶ X)
    {U V : X.Opens} (h : V ≤ U) (hV : ⊤ ≤ p ⁻¹ᵁ V) (hU : ⊤ ≤ p ⁻¹ᵁ U)
    (r : Γ(X, U)) :
    ev p hV (X.presheaf.map (homOfLE h).op r) = ev p hU r := by
  have hh : X.presheaf.map (homOfLE h).op ≫ ev p hV = ev p hU := by
    change X.presheaf.map (homOfLE h).op ≫ p.appLE V ⊤ hV ≫ _ = p.appLE U ⊤ hU ≫ _
    rw [Scheme.Hom.map_appLE_assoc]
  exact ConcreteCategory.congr_hom hh r

/-- The original rational evaluation commutes with the literal
pullback of the original powered section. -/
theorem actualLinePowerRationalFrameEvaluation_pullback {Y : Scheme.{0}} (f : Y ⟶ X)
    (p : Spec (CommRingCat.of K) ⟶ Y) {i : ι}
    (hy : ⊤ ≤ p ⁻¹ᵁ ((⊤ : Y.Opens) ⊓ f ⁻¹ᵁ O i))
    (hx : ⊤ ≤ (p ≫ f) ⁻¹ᵁ W O i) {d : ℕ} (s : actualZariskiLinePowerSections O u d) :
    actualLinePowerRationalFrameEvaluation (fun i => f ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f) p hy
        (actualZariskiLinePowerSections_pullback O u f d s) =
      actualLinePowerRationalFrameEvaluation O u (p ≫ f) hx s := by
  have hh : f.app (W O i) ≫ ev p hy = ev (p ≫ f) hx := by
    change f.app (W O i) ≫ p.appLE (f ⁻¹ᵁ W O i) ⊤ hy ≫ _ =
      (p ≫ f).appLE (W O i) ⊤ hx ≫ _
    rw [Scheme.Hom.app_eq_appLE f, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
  exact ConcreteCategory.congr_hom hh (s.val i)

/-- Changing the original frame multiplies the recovered value by the
actual original rational evaluation of the transition, to the same power. -/
theorem actualLinePowerRationalFrameEvaluation_transition
    (p : Spec (CommRingCat.of K) ⟶ X) {i j : ι}
    (hi : ⊤ ≤ p ⁻¹ᵁ W O i) (hj : ⊤ ≤ p ⁻¹ᵁ W O j)
    (hij : ⊤ ≤ p ⁻¹ᵁ (O i ⊓ O j)) {d : ℕ}
    (s : actualZariskiLinePowerSections O u d) :
    actualLinePowerRationalFrameEvaluation O u p hi s =
      (ev p hij (u i j)) ^ d * actualLinePowerRationalFrameEvaluation O u p hj s := by
  let R := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
  let l : R ≤ W O i := inf_le_inf_left _ inf_le_left
  let r : R ≤ W O j := inf_le_inf_left _ inf_le_right
  let k : R ≤ O i ⊓ O j := inf_le_right
  have hR : ⊤ ≤ p ⁻¹ᵁ R := by
    intro x hx
    exact ⟨trivial, hij hx⟩
  have h₀ := congrArg (ev p hR) (s.property i j)
  change ev p hR (X.presheaf.map (homOfLE l).op (s.val i)) =
    ev p hR (X.presheaf.map (homOfLE k).op (u i j ^ d) *
      X.presheaf.map (homOfLE r).op (s.val j)) at h₀
  rw [map_mul, ringEvaluation_restrict p l hR hi, ringEvaluation_restrict p k hR hij,
    ringEvaluation_restrict p r hR hj, map_pow] at h₀
  exact h₀

end WP.AlgebraicGeometry.MarkedCurves

import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer
import Papers.WP.Proof.Geometry.PowerAxisRange
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces

/-! A physical lifted cuff parametrization agrees with any original
primitive representative up to a literal deck, origin and direction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial Axial.Classification
open WP.Geometry.HyperbolicCollar WP.External.HyperbolicPacking

private theorem same_matrix_axis_range {A B : SL(2, ℝ)}
    (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|) (h : A = B) :
    range (hyperbolicAxis A hA) = range (hyperbolicAxis B hB) := by
  subst B
  rfl

/-- The written original axis can be used to read every phase of the
actual lifted cuff, keeping the genuine deck carrying its full line. -/
theorem actual_primitive_cuff_phase_on_lift
    (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]
    (a : PrimitiveAxis (DeckGroup Δ) univ) (g : Δ) (u : ℝ → ℍ)
    (hu : Isometry u) (hU : range u ⊆ axisLift Δ (Classes.classOf Δ a) g) :
    ∃ (q : Δ) (s ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, u t = (q : SL(2, ℝ)) • a.axis (s+ε*t) := by
  let c := Classes.classOf Δ a
  let v := Classes.representative Δ c
  let A := (deckEquiv Δ).symm a.deck
  let B := (deckEquiv Δ).symm v.deck
  have hA := representedAxis_hyperbolic Δ a A ((deckEquiv Δ).apply_symm_apply a.deck).symm
  have hB := representedAxis_hyperbolic Δ v B ((deckEquiv Δ).apply_symm_apply v.deck).symm
  have hRangeA := representedAxis_range_eq Δ a A hA ((deckEquiv Δ).apply_symm_apply a.deck).symm
  have hRangeB := representedAxis_range_eq Δ v B hB ((deckEquiv Δ).apply_symm_apply v.deck).symm
  have hRel := (Classes.class_eq_iff Δ a v).mp (Classes.class_representative Δ c).symm
  obtain ⟨k,hk⟩ := conjugateOrInverse_pullback Δ hRel
  have hConj : range v.axis = range (fun r => (k : SL(2, ℝ)) • a.axis r) := by
    change range v.axis = range ((fun x : ℍ => (k : SL(2, ℝ)) • x) ∘ a.axis)
    rw [range_comp,hRangeA,hRangeB]
    rcases hk with h | h
    · change B = k*A*k⁻¹ at h
      have h' : (B : SL(2, ℝ)) = (k : SL(2, ℝ)) * (A : SL(2, ℝ)) * (k : SL(2, ℝ))⁻¹ :=
        congrArg Subtype.val h
      have hB' : 2 < |Matrix.trace ((k : SL(2, ℝ)) * (A : SL(2, ℝ)) * (k : SL(2, ℝ))⁻¹).val| :=
        h' ▸ hB
      have hEq := range_hyperbolicAxis_conjugate A k hA hB'
      change _ = range ((fun x : ℍ => (k : SL(2, ℝ)) • x) ∘ hyperbolicAxis A hA) at hEq
      rw [range_comp] at hEq
      exact (same_matrix_axis_range hB hB' h').trans hEq
    · change B = k*A⁻¹*k⁻¹ at h
      have h' : (B : SL(2, ℝ)) =
          (k : SL(2, ℝ)) * (A : SL(2, ℝ))⁻¹ * (k : SL(2, ℝ))⁻¹ := congrArg Subtype.val h
      have hA' : 2 < |Matrix.trace ((A : SL(2, ℝ))⁻¹).val| := by
        simpa only [Axial.Uniqueness.trace_inv] using hA
      have hB' : 2 < |Matrix.trace
          ((k : SL(2, ℝ)) * (A : SL(2, ℝ))⁻¹ * (k : SL(2, ℝ))⁻¹).val| := h' ▸ hB
      have hEq := range_hyperbolicAxis_conjugate (A : SL(2, ℝ))⁻¹ k hA' hB'
      have hInv := range_hyperbolicAxis_eq_of_zpow (A : SL(2, ℝ))⁻¹ A hA' hA (-1) (by simp)
      change _ = range ((fun x : ℍ => (k : SL(2, ℝ)) • x) ∘
        hyperbolicAxis (A : SL(2, ℝ))⁻¹ hA') at hEq
      rw [range_comp,hInv] at hEq
      exact (same_matrix_axis_range hB hB' h').trans hEq
  let q := g*k
  let a' (t : ℝ) := (q : SL(2, ℝ)) • a.axis t
  have hA' : Isometry a' := (isometry_smul ℍ (q : SL(2, ℝ))).comp a.isometry
  have hRange : range a' = axisLift Δ c g := by
    rw [← cutLiftAxis_range]
    change range (fun t => ((g*k : Δ) : SL(2, ℝ)) • a.axis t) =
      range (fun t => (g : SL(2, ℝ)) • v.axis t)
    rw [Subgroup.coe_mul]
    simp only [mul_smul]
    change range ((fun x : ℍ => (g : SL(2, ℝ)) • x) ∘
      (fun t => (k : SL(2, ℝ)) • a.axis t)) =
      range ((fun x : ℍ => (g : SL(2, ℝ)) • x) ∘ v.axis)
    rw [range_comp,range_comp,hConj]
  obtain ⟨s,hs | hs⟩ := actual_coincident_axis_parameters a' u hA' hu (hRange ▸ hU)
  · exact ⟨q,s,1,Or.inl rfl,fun t => by simpa only [one_mul] using hs t⟩
  · exact ⟨q,s,-1,Or.inr rfl,fun t => by simpa only [neg_one_mul,sub_eq_add_neg] using hs t⟩

end WP.Geometry.HyperbolicModel.FiniteCut

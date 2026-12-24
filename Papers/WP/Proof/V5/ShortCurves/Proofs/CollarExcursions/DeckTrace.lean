import Papers.WP.Proof.Geometry.HyperbolicAxisClassification
import Papers.WP.Proof.External.HyperbolicSurfacePacking

/-! A pointwise SL representative of the actual free deck-isometry action
has no elliptic trace. No raw SL preimage is declared free, and no globally
coherent SL lift is assumed or inferred from a pointwise representative. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
universe u v
namespace WP.V5.Stage1.CollarExcursions
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

lemma actual_deck_matrix_trace_gap (S : QuotientSurface.{u}) (δ : S.Γ)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) :
    2 ≤ |Matrix.trace M.val| := by
  by_contra h
  have hlt : |Matrix.trace M.val| < 2 := lt_of_not_ge h
  obtain ⟨z,hz⟩ := exists_fixedPoint_of_abs_trace_lt_two M hlt
  have hδ : δ = 1 := S.free δ z ((hM z).trans hz)
  have hall (q : ℍ) : M • q = q := by
    rw [←hM q,hδ]
    rfl
  let g := Matrix.SpecialLinearGroup.mapGL ℝ M
  have hgval : g.val = M.val := by simp [g]
  have hdet : g.val.det = 1 := hgval ▸ M.property
  have hell : g.IsElliptic := by
    change g.val.discr < 0
    rw [Matrix.discr_fin_two,hgval,M.property]
    have hh := abs_lt.mp hlt
    nlinarith [sq_nonneg (Matrix.trace M.val)]
  let z₀ : ℍ := ⟨⟨0,1⟩,by norm_num⟩
  let z₁ : ℍ := ⟨⟨0,2⟩,by norm_num⟩
  have h₀ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt
    (by rw [hdet]; norm_num) hell).mp (hall z₀)
  have h₁ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt
    (by rw [hdet]; norm_num) hell).mp (hall z₁)
  have he : z₀ = z₁ := h₀.trans h₁.symm
  have hi := congrArg UpperHalfPlane.im he
  norm_num [z₀,z₁] at hi

/-- The existing original orientation field supplies exactly such a matrix;
its trace gap follows from the actual deck freeness, not SL preimage freeness. -/
theorem actual_deck_has_matrix_trace_gap (S : QuotientSurface.{u}) (δ : S.Γ) :
    ∃ M : SL(2, ℝ), (∀ z : ℍ, δ.val z = M • z) ∧ 2 ≤ |Matrix.trace M.val| := by
  obtain ⟨M,hM⟩ := S.orientation_preserving δ
  exact ⟨M,hM,actual_deck_matrix_trace_gap S δ M hM⟩

/-- Any chosen pointwise representative of the actual primitive deck element
has the original positive-period real axis and is genuinely hyperbolic. -/
lemma actual_primitive_matrix_hyperbolic (S : QuotientSurface.{u})
    (C : PrimitiveGeometry.{u,v} S) (γ : C.Primitive)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, (C.representative γ).deck.val z = M • z) :
    2 < |Matrix.trace M.val| := by
  apply hyperbolic_of_positive_axis M (C.representative γ).axis
    (C.representative γ).isometry (C.representative γ).period
    (C.representative γ).period_pos
  intro t
  rw [←hM]
  exact (C.representative γ).translates t

/-- Products of chosen pointwise representatives represent the actual product
in the original free deck-isometry group, without a globally chosen lift. -/
lemma actual_matrix_mul_representation (S : QuotientSurface.{u}) (δ η : S.Γ)
    (M N : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z)
    (hN : ∀ z : ℍ, η.val z = N • z) (z : ℍ) :
    (δ*η).val z = (M*N) • z := by
  change δ.val (η.val z) = (M*N) • z
  rw [hM,hN,mul_smul]

lemma actual_matrix_inv_representation (S : QuotientSurface.{u}) (δ : S.Γ)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z) (z : ℍ) :
    (δ⁻¹).val z = M⁻¹ • z := by
  have he : M • ((δ⁻¹).val z) = z := by
    rw [←hM]
    change δ.val (δ.val.symm z) = z
    exact δ.val.apply_symm_apply z
  calc
    _ = M⁻¹ • (M • ((δ⁻¹).val z)) := by rw [inv_smul_smul]
    _ = _ := congrArg (fun q : ℍ => M⁻¹ • q) he

/-- Every finite product trace bound can therefore use the actual deck
freeness; no freeness of the central ±I SL preimage is needed or asserted. -/
lemma actual_matrix_product_trace_gap (S : QuotientSurface.{u}) (δ η : S.Γ)
    (M N : SL(2, ℝ)) (hM : ∀ z : ℍ, δ.val z = M • z)
    (hN : ∀ z : ℍ, η.val z = N • z) : 2 ≤ |Matrix.trace (M*N).val| :=
  actual_deck_matrix_trace_gap S (δ*η) (M*N)
    (actual_matrix_mul_representation S δ η M N hM hN)

/-- Exact same-object period and trace identification for any pointwise matrix
representative of the original primitive. No unrelated axis or model is used. -/
theorem actual_primitive_matrix_identification (S : QuotientSurface.{u})
    (C : PrimitiveGeometry.{u,v} S) (γ : C.Primitive)
    (M : SL(2, ℝ)) (hM : ∀ z : ℍ, (C.representative γ).deck.val z = M • z) :
    C.length γ = WP.Geometry.HyperbolicModel.Axial.translationLength M ∧
    C.trace γ = S.project '' Set.range
      (WP.Geometry.HyperbolicModel.Axial.Classification.hyperbolicAxis M
        (actual_primitive_matrix_hyperbolic S C γ M hM)) := by
  have ht (t : ℝ) : M • (C.representative γ).axis t =
      (C.representative γ).axis (t+(C.representative γ).period) := by
    rw [←hM]
    exact (C.representative γ).translates t
  constructor
  · exact WP.Geometry.HyperbolicModel.Axial.Uniqueness.period_eq_translationLength M
      (C.representative γ).axis (C.representative γ).isometry
      (C.representative γ).period (C.representative γ).period_pos ht
  · unfold PrimitiveGeometry.trace
    rw [WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq M
      (actual_primitive_matrix_hyperbolic S C γ M hM)
      (C.representative γ).axis (C.representative γ).isometry
      (C.representative γ).period (C.representative γ).period_pos ht]

end WP.V5.Stage1.CollarExcursions

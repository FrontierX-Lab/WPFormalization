import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalPoleDualCoordinates

/-! Glue the two semilinear evaluations to an actual lift of the contraction
over the given affine neighbourhood of the retained marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole.DualCoordinates

variable {S X Y : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]
    {c : X ⟶ Y} {B : Y.affineOpens} {s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val)}
    (P : DualCoordinates c B s)

private abbrev W := c ⁻¹ᵁ B.val
private abbrev V := W (c := c) (B := B) ⊓ actualSectionComplement σ
private abbrev T := s.U.val ⊓ V (σ := σ) (c := c) (B := B)
private abbrev A := Γ(Y,B.val)
private abbrev J := (σ ≫ c).ker.ideal B
private abbrev M := Module.Dual (A (B := B)) (J (σ := σ) (c := c) (B := B))
private abbrev T₁ : T (s := s) ≤ s.U.val := inf_le_left
private abbrev T₂ : T (s := s) ≤ V (σ := σ) (c := c) (B := B) := inf_le_right
private abbrev res {U D : X.Opens} (h : D ≤ U) := openCoefficientRestriction (X := X) h

private theorem res_res {U D E : X.Opens} (k : E ≤ D) (h : D ≤ U)
    (z : Γ(X, U)) : res k (res h z) = res (k.trans h) z := by
  unfold res
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

private theorem coeff (r : A (B := B)) :
    res (T₁ (s := s)) (onChart c B s r) =
      res (T₂ (s := s)) (offMark (σ := σ) c B r) := by
  change res _ (res _ (c.app B.val r)) = res _ (res _ (c.app B.val r))
  rw [res_res, res_res]

private theorem parameter_unit :
    IsUnit (res (T₁ (s := s)) s.t) := by
  have h : T (s := s) ≤ X.basicOpen s.t := by
    rw [s.basic]
    exact fun _ hx => ⟨hx.1,hx.2.2⟩
  have e := (X.toRingedSpace.isUnit_res_basicOpen s.t).map (res h)
  change IsUnit (res h (res (X.basicOpen_le s.t) s.t)) at e
  rw [res_res] at e
  exact e

/-- The transition between the two line evaluations is multiplication
by the restriction of the original regular parameter. -/
theorem transition (η : M (σ := σ) (c := c) (B := B)) :
    res (T₁ (s := s)) (P.chart η) =
      res (T₂ (s := s)) (P.off η) * res (T₁ (s := s)) s.t := by
  let j : T (s := s) ≤ s.U.val ⊓ actualSectionComplement σ :=
    fun _ hx => ⟨hx.1,hx.2.2⟩
  have he := congrArg (res j) s.pole
  change res j (res _ s.t * res _ s.f) = res j (res _ (1 + s.t * s.a)) at he
  rw [map_mul, res_res, res_res, res_res] at he
  obtain ⟨r,u,hr,hu⟩ := P.values η
  rw [hr, hu, map_add, map_mul, map_mul, coeff, coeff, ← he,
    map_add, map_mul, add_mul, mul_assoc, mul_comm (res _ s.f) (res _ s.t)]

/-- Chart value on the whole open around the marked point. -/
def chartMap : s.U.val.toScheme ⟶ actualAffineIdealDualProj (σ ≫ c).ker B :=
  s.U.val.toSpecΓ ≫ actualSymmetricProjEvaluation _ P.chart P.chart_span
    (LinearEquiv.refl _ _)

/-- Chart value off the original mark, including the rest of the exceptional locus. -/
def offMap : (V (σ := σ) (c := c) (B := B)).toScheme ⟶
    actualAffineIdealDualProj (σ ≫ c).ker B :=
  (V (σ := σ) (c := c) (B := B)).toSpecΓ ≫ actualSymmetricProjEvaluation _ P.off P.off_span
    (LinearEquiv.refl _ _)

set_option maxHeartbeats 1900000 in
-- Both projective restrictions are evaluated on exactly the same coefficient ring.
/-- The projective maps agree as scheme morphisms on the scheme-theoretic overlap. -/
theorem compatible :
    X.homOfLE (T₁ (s := s)) ≫ P.chartMap = X.homOfLE (T₂ (s := s)) ≫ P.offMap := by
  let D := T (s := s)
  let b := res (T₁ (s := s))
  let b' := res (T₂ (s := s))
  let g := b.comp (onChart c B s)
  let k : M (σ := σ) (c := c) (B := B) →ₛₗ[g] Γ(X,D) := {
    toFun := fun z => b (P.chart z)
    map_add' := by intro x y; rw [map_add,map_add]
    map_smul' := by intro a x; rw [map_smulₛₗ, smul_eq_mul, map_mul]; rfl }
  have hk : Submodule.span Γ(X,D) (Set.range k) = ⊤ := by
    apply actualEvaluation_span_of_unit g k (idealDualCoefficientInclusion _ 1)
    change IsUnit (b (P.chart _))
    rw [P.chart_coeff, map_one, one_mul]
    exact parameter_unit
  have h₁ := actualSymmetricProjEvaluation_rescale _ P.chart P.chart_span g k hk b 1
    isUnit_one rfl (fun _ => (mul_one _).symm)
  have h₂ := actualSymmetricProjEvaluation_rescale _ P.off P.off_span g k hk b' (b s.t)
    parameter_unit (RingHom.ext (coeff (s := s))) P.transition
  have h := congrArg (D.toSpecΓ ≫ ·) (h₁.symm.trans h₂)
  unfold chartMap offMap
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc D _ (T₁ (s := s)),
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc D _ (T₂ (s := s))]
  exact h

/-- A lift of the canonical contraction to the actual ideal-dual Proj above
the retained affine neighbourhood, with both exact chart identities. -/
theorem exists_projectiveLift :
    ∃ w : (c ⁻¹ᵁ B.val).toScheme ⟶ actualAffineIdealDualProj (σ ≫ c).ker B,
      X.homOfLE s.inside ≫ w = P.chartMap ∧
      X.homOfLE (show V (σ := σ) (c := c) (B := B) ≤ c ⁻¹ᵁ B.val from inf_le_left) ≫ w =
        P.offMap := by
  refine actualTwoOpenComparison_glue _ _ ?_ _ _ P.compatible
  intro x hx
  by_cases h : x ∈ Set.range σ
  · exact Or.inl (s.covers h)
  · exact Or.inr ⟨hx,h⟩

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkSimplePole.DualCoordinates

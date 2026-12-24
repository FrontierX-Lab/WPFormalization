import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientSectionBasicOpen

/-! The actual quotient section evaluates the original homogeneous fractions on its affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {R B M L : Type} [CommRing R] [CommRing B] [AddCommMonoid M] [Module R M]
  [AddCommMonoid L] [Module B L] (f : R →+* B) (l : M →ₛₗ[f] L) (hl : Function.Surjective l)
  (e : L ≃ₗ[B] B) (m : M) (hm : e (l m) = 1)

private abbrev G := symmetricPresentationGrading R M
private abbrev H := symmetricPresentationGrading B L
private abbrev a := symmetricPresentationGenerator R M m
local instance quotientEvaluationG : GradedAlgebra (G (R := R) (M := M)) := symmetricPresentation_gradedAlgebra R M
local instance quotientEvaluationH : GradedAlgebra (H (B := B) (L := L)) := symmetricPresentation_gradedAlgebra B L

private theorem aDegree : a m ∈ G (R := R) (M := M) 1 := by
  rw [show G (R := R) (M := M) 1 = LinearMap.range (symmetricPresentationGenerator R M) from
    symmetricPresentation_degreeOne R M]
  exact ⟨m, rfl⟩

/-- Actual evaluation in the trivialized target marking line. -/
def intrinsicMarkLineEvaluation : SymmetricPresentation B L →ₐ[B] B :=
  (SymmetricAlgebra.lift e.toLinearMap).comp (symmetricPresentationEquiv B L).symm.toAlgHom

/-- The actual affine fraction evaluation sees the original value on each generator. -/
theorem intrinsicMarkLineEvaluation_generator (x : L) :
    intrinsicMarkLineEvaluation e (symmetricPresentationGenerator B L x) = e x := by
  rw [← symmetricPresentationEquiv_ι]
  change (SymmetricAlgebra.lift e.toLinearMap)
    ((symmetricPresentationEquiv B L).symm (symmetricPresentationEquiv B L (SymmetricAlgebra.ι B L x))) = _
  rw [AlgEquiv.symm_apply_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

private def targetAwayEvaluation (z : SymmetricPresentation B L) (hz : intrinsicMarkLineEvaluation e z = 1) :
    Away (H (B := B) (L := L)) z →+* B :=
  (Localization.awayLift (intrinsicMarkLineEvaluation e).toRingHom z (by
    change IsUnit (intrinsicMarkLineEvaluation e z)
    rw [hz]
    exact isUnit_one)).comp (algebraMap (Away (H (B := B) (L := L)) z) (Localization.Away z))

section FromGradedChart

variable {C : Type} [CommRing C] [Algebra R C] {Γ : ℕ → Submodule R C} [GradedAlgebra Γ]
  (k : Γ →+*ᵍ H (B := B) (L := L)) (s : C)

/-- Evaluation of the actual degree-zero chart map in the trivialized
rank-one marking line. -/
def actualRankOneProjChartEvaluation (hs : intrinsicMarkLineEvaluation e (k s) = 1) : Away Γ s →+* B :=
  (targetAwayEvaluation e (k s) hs).comp (Away.map k s)

/-- The genuine homogeneous fraction reads as its numerator because the
chosen denominator has value one in the original marking line. -/
theorem actualRankOneProjChartEvaluation_mk (hs : intrinsicMarkLineEvaluation e (k s) = 1)
    (hd : s ∈ Γ 1) (n : ℕ) (x : C) (hx : x ∈ Γ (n • (1 : ℕ))) :
    actualRankOneProjChartEvaluation e k s hs (Away.mk Γ hd n x hx) = intrinsicMarkLineEvaluation e (k x) := by
  unfold actualRankOneProjChartEvaluation
  rw [RingHom.comp_apply, Away.map_mk]
  let F := intrinsicMarkLineEvaluation e
  let z := k s
  have hf : F z * 1 = 1 := by rw [mul_one]; exact hs
  have hUnit : IsUnit (F.toRingHom z) := isUnit_iff_exists_inv.mpr ⟨1, hf⟩
  change Localization.awayLift F.toRingHom z hUnit (Localization.mk (k x) ⟨z ^ n, n, rfl⟩) = F.toRingHom (k x)
  simpa only [one_pow, mul_one] using Localization.awayLift_mk F.toRingHom z (k x) 1 hf n

/-- The rank-one projective point itself is computed by the genuine affine
ring homomorphism on the chart whose denominator has value one. -/
theorem actualRankOneProjSection_chart
    (hk : HomogeneousIdeal.irrelevant (H (B := B) (L := L)) ≤ (HomogeneousIdeal.irrelevant Γ).map k)
    (hd : s ∈ Γ 1) (hs : intrinsicMarkLineEvaluation e (k s) = 1) :
    letI := intrinsicSymmetricProj_toBase_isIso_of_rankOne e
    inv (intrinsicSymmetricProj_toBase B L) ≫ Proj.map k hk =
      Spec.map (CommRingCat.ofHom (actualRankOneProjChartEvaluation e k s hs)) ≫
        Proj.awayι Γ s hd Nat.zero_lt_one := by
  let H₀ := H (B := B) (L := L)
  let z := k s
  let r := targetAwayEvaluation e z hs
  let j := Proj.awayι H₀ z (k.map_mem hd) Nat.zero_lt_one
  let q := intrinsicSymmetricProj_toBase B L
  let : IsIso q := intrinsicSymmetricProj_toBase_isIso_of_rankOne e
  have hz : (Spec.map (CommRingCat.ofHom r) ≫ j) ≫ q = 𝟙 _ := by
    rw [Category.assoc]
    change Spec.map (CommRingCat.ofHom r) ≫ (j ≫ Proj.toSpecZero H₀ ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (H₀ 0)))) = 𝟙 _
    rw [← Category.assoc j, Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro v
    let F := intrinsicMarkLineEvaluation e
    have hUnit : IsUnit (F.toRingHom z) := by
      change IsUnit (intrinsicMarkLineEvaluation e (k s))
      rw [hs]
      exact isUnit_one
    change Localization.awayLift F.toRingHom z hUnit (algebraMap (SymmetricPresentation B L) (Localization.Away z)
      (algebraMap B (SymmetricPresentation B L) v)) = v
    rw [IsLocalization.Away.lift_eq]
    exact F.commutes v
  have hw : Spec.map (CommRingCat.ofHom r) ≫ j = inv q :=
    (cancel_mono q).mp (hz.trans (IsIso.inv_hom_id q).symm)
  change inv q ≫ Proj.map k hk = _
  rw [← hw, Category.assoc, Proj.awayι_comp_map, ← Category.assoc, ← Spec.map_comp]
  rfl

end FromGradedChart

/-- The actual degree-one affine evaluation gives the whole original
scheme-valued quotient marking, including its map on functions. -/
theorem intrinsicSymmetricProjQuotientSection_chart (hm : e (l m) = 1) :
    intrinsicSymmetricProjQuotientSection f l hl e =
      Spec.map (CommRingCat.ofHom (actualRankOneProjChartEvaluation e
        (symmetricProjGradedRestriction f l) (a m) (by
          rw [show (symmetricProjGradedRestriction f l) (a m) = symmetricPresentationGenerator B L (l m) from
            symmetricPresentationSemilinear_generator f l m, intrinsicMarkLineEvaluation_generator, hm]))) ≫
        Proj.awayι (G (R := R) (M := M)) (a m) (aDegree m) Nat.zero_lt_one := by
  let hs : Submodule.span B (Set.range l) = ⊤ := by rw [Set.range_eq_univ.mpr hl, Submodule.span_univ]
  exact actualRankOneProjSection_chart e (symmetricProjGradedRestriction f l) (a m)
    (symmetricProjGradedRestriction_irrelevant f l hs) (aDegree m) _

end WP.AlgebraicGeometry

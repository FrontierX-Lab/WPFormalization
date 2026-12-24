import Papers.WP.Proof.AlgebraicGeometry.ActualSymmetricProjRatioEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualPoleSpecialization

/-! The two generator charts cover the actual ideal dual Proj. The
scheme-theoretic marking is the zero scheme of the inverse pole coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry.ActualProjRatio

variable {A M : Type} [CommRing A] [AddCommMonoid M] [Module A M] (m : M)

private abbrev G := symmetricPresentationGrading
private abbrev g := symmetricPresentationGenerator
local instance ratioMarkGrading (R L : Type) [CommRing R] [AddCommMonoid L] [Module R L] :
    GradedAlgebra (G R L) := symmetricPresentation_gradedAlgebra R L

/-- The overlap with any other generator chart is an actual principal open. -/
theorem preimage (x : M) : ι (A := A) m ⁻¹ᵁ actualEvaluationOpen (A := A) x =
    PrimeSpectrum.basicOpen (ratio (A := A) m x) := by
  simpa only [ι, actualEvaluationOpen, ratio, Away.isLocalizationElem, pow_one] using
    Proj.awayι_preimage_basicOpen (𝒜 := G A M)
      (degree m) Nat.zero_lt_one (degree x) Nat.zero_lt_one

open MarkedCurves

section Ideal

variable (I : Ideal A) (τ : Module.Dual A I)
    (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)
    (hu : IsUnit (e (idealDualCanonicalQuotient I τ)))

private abbrev α := idealDualCoefficientInclusion I 1

include hu in
/-- Both actual charts together cover the whole symmetric projectivization. -/
theorem dual_cover :
    ⊤ ≤ actualEvaluationOpen (A := A) (α I) ⊔ actualEvaluationOpen (A := A) τ := by
  let N := Module.Dual A I
  intro x _
  by_cases ha : x ∈ actualEvaluationOpen (A := A) (α I)
  · exact Or.inl ha
  right
  change x ∈ actualEvaluationOpen (A := A) τ
  rw [actualEvaluationOpen, Proj.mem_basicOpen, not_not] at ha
  rw [actualEvaluationOpen, Proj.mem_basicOpen]
  intro ht
  have hh : (HomogeneousIdeal.irrelevant (G A N)).toIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro n hn y hy
    have hOne {z : SymmetricPresentation A N} (hz : z ∈ G A N 1) :
        z ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [show G A N 1 = LinearMap.range (g A N) from symmetricPresentation_degreeOne A N] at hz
      obtain ⟨l,rfl⟩ := hz
      obtain ⟨a,b,rfl⟩ := actualIdealDual_generated_by_pole I τ e hu l
      rw [show idealDualCoefficientInclusion I a = a • α I by
        rw [α,← map_smul,smul_eq_mul,mul_one], map_add,map_smul,map_smul,
        Algebra.smul_def,Algebra.smul_def]
      exact x.asHomogeneousIdeal.toIdeal.add_mem
        (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ ha)
        (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ ht)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [show G A N (k + 1) = G A N 1 ^ (k + 1) from
      polynomialQuotient_component_pow (symmetricLinearityIdeal A N) _, Submodule.pow_succ] at hy
    exact Submodule.mul_induction_on' (fun _ _ _ hz =>
      x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hOne hz))
      (fun _ _ _ _ h₁ h₂ => x.asHomogeneousIdeal.toIdeal.add_mem h₁ h₂) hy
  exact x.not_irrelevant_le hh

private abbrev v := ratio (A := A) τ (α I)

include hu in
private theorem kernel (q : Chart (A := A) τ →+* A ⧸ I)
    (hc : ∀ a, q (coeff τ a) = Ideal.Quotient.mk I a)
    (ht : q (v I τ) = 0) (x : Chart (A := A) τ) :
    q x = 0 ↔ v I τ ∣ x := by
  constructor
  · intro hx
    let J := Ideal.span {v I τ}
    let p := Ideal.Quotient.mk J
    let D := (p.comp (coeff τ)).range
    let R := D.comap p
    have hr : R = ⊤ := by
      apply generated_dual I τ e hu τ
      · exact fun a => ⟨a,rfl⟩
      · change p (v I τ) ∈ D
        rw [show p (v I τ) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Set.mem_singleton _))]
        exact D.zero_mem
      · rw [ratio_self]
        exact R.one_mem
    obtain ⟨a,ha⟩ : x ∈ R := by rw [hr]; trivial
    change p (coeff τ a) = p x at ha
    have hd : v I τ ∣ coeff τ a - x := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha)
    have hI : a ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      obtain ⟨b,hb⟩ := hd
      have h := congrArg q hb
      rw [map_sub,hx,sub_zero,hc,map_mul,ht,zero_mul] at h
      exact h
    have h' := dual_relation I τ τ ⟨a,hI⟩
    rw [ratio_self,mul_one] at h'
    have ha' : v I τ ∣ coeff τ a := h'.symm ▸ dvd_mul_left _ _
    exact (dvd_sub_right ha').mp hd
  · rintro ⟨a,rfl⟩
    rw [map_mul,ht,zero_mul]

include hu in
/-- The inverse pole coordinate cuts out the full original quotient marking,
without passing to its reduction. -/
theorem dual_mark :
    ∃ q : Chart (A := A) τ →+* A ⧸ I, (∀ x, q x = 0 ↔ v I τ ∣ x) ∧
      idealDualCanonicalMark I e = Spec.map (CommRingCat.ofHom q) ≫ ι τ := by
  let p := Ideal.Quotient.mk I
  let l : Module.Dual A I →ₛₗ[p] A ⧸ I := {
    toFun := fun x => e (idealDualCanonicalQuotient I x) * hu.unit.inv
    map_add' := by intro x y; rw [map_add, map_add, add_mul]
    map_smul' := by
      intro a x
      rw [map_smulₛₗ, map_smul, smul_eq_mul, mul_assoc, smul_eq_mul] }
  have hl : l τ = 1 := hu.unit.val_inv
  have hc (a : A) : l (idealDualCoefficientInclusion I a) = 0 := by
    have hh : idealDualCanonicalQuotient I (idealDualCoefficientInclusion I a) = 0 := by
      change Submodule.Quotient.mk (idealDualCoefficientInclusion I a) =
        (0 : IdealDualCoefficientCokernel I)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨a,rfl⟩
    change e (idealDualCanonicalQuotient I _) * _ = 0
    rw [hh,map_zero,zero_mul]
  have hs := actualEvaluation_span_of_unit p l τ (hl.symm ▸ isUnit_one)
  obtain ⟨q,hq,hp,he⟩ := evaluation τ p l hs hl
  refine ⟨q,kernel I τ e hu q hp ((hq _).trans (hc 1)),?_⟩
  have h := actualIdealDualPole_specialization I τ e hu p l hs
    (RingHom.id _) (RingHom.id _) rfl hc hl
  have hi : Spec.map (CommRingCat.ofHom (RingHom.id (A ⧸ I))) = 𝟙 _ := Spec.map_id _
  rw [hi,Category.id_comp,Category.id_comp] at h
  exact h.symm.trans he

end Ideal

end WP.AlgebraicGeometry.ActualProjRatio

import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility
import Papers.WP.Proof.Local.BallBorel.NonellipticTraceProof

/-! Positive upper-triangular representatives form a faithful local
lift in any chosen frame. The construction uses no global coherent lift. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.RootedHolonomy.PositiveFrame

open WP.V5.Local.Joint WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.Axial

abbrev project : SL(2, ℝ) →* G := QuotientGroup.mk' _

theorem project_neg (A : SL(2, ℝ)) : project (-A) = project A := by
  apply pslToIsometryHom_injective
  apply IsometryEquiv.ext
  intro z
  change (-A) • z = A • z
  exact UpperHalfPlane.neg_smul A z

/-- The positive branch of the upper-triangular real special linear group. -/
def upperPositive : Subgroup SL(2, ℝ) where
  carrier := {A | A 1 0 = 0 ∧ 0 < A 0 0}
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
      0 < (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    norm_num
  mul_mem' := by
    intro A B hA hB
    obtain ⟨hA, hA₀⟩ := hA
    obtain ⟨hB, hB₀⟩ := hB
    change (A.val*B.val) 1 0 = 0 ∧ 0 < (A.val*B.val) 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, zero_mul, mul_zero, add_zero]
    exact ⟨trivial, mul_pos hA₀ hB₀⟩
  inv_mem' := by
    intro A hA
    obtain ⟨hA, hA₀⟩ := hA
    have hd : A 0 0 * A 1 1 = 1 := by
      have hdet := A.property
      rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hdet
      exact hdet
    change Matrix.adjugate A.val 1 0 = 0 ∧ 0 < Matrix.adjugate A.val 0 0
    simp only [Matrix.adjugate_fin_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.of_apply, hA, neg_zero, true_and]
    by_contra! hneg
    have hn := mul_nonpos_of_nonneg_of_nonpos hA₀.le hneg
    linarith

/-- The projection uses the original deck element in its original frame. -/
def projectInFrame (P : SL(2, ℝ)) : SL(2, ℝ) →* G :=
  project.comp (MulAut.conj P).toMonoidHom

theorem projectInFrame_eq (P A : SL(2, ℝ)) :
    projectInFrame P A = MulAut.conj (project P) (project A) := by
  change project (P*A*P⁻¹) = MulAut.conj (project P) (project A)
  rw [map_mul, map_mul, map_inv, MulAut.conj_apply]

theorem projectInFrame_surjective (P : SL(2, ℝ)) :
    Function.Surjective (projectInFrame P) := by
  intro b
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective ((MulAut.conj (project P)).symm b)
  refine ⟨B, ?_⟩
  rw [projectInFrame_eq]
  change project B = (MulAut.conj (project P)).symm b at hB
  rw [hB, MulEquiv.apply_symm_apply]

theorem projectInFrame_neg (P A : SL(2, ℝ)) :
    projectInFrame P (-A) = projectInFrame P A := by
  rw [projectInFrame_eq, projectInFrame_eq, project_neg]

/-- Replace an upper-triangular representative by its unique central sign
having positive leading entry. -/
theorem exists_positive_of_upper (P B : SL(2, ℝ)) (hB : B 1 0 = 0) :
    ∃ B' ∈ upperPositive, projectInFrame P B' = projectInFrame P B := by
  by_cases hPos : 0 < B 0 0
  · exact ⟨B, ⟨hB,hPos⟩, rfl⟩
  · have hdet : B 0 0 * B 1 1 = 1 := by
      have hdet := B.property
      rw [Matrix.det_fin_two, hB, mul_zero, sub_zero] at hdet
      exact hdet
    have hn : B 0 0 ≠ 0 := by
      intro h; rw [h,zero_mul] at hdet; norm_num at hdet
    refine ⟨-B, ?_, projectInFrame_neg P B⟩
    change -(B 1 0) = 0 ∧ 0 < -(B 0 0)
    exact ⟨by simp [hB], neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hPos) hn)⟩

/-- The positive framed representatives of the original subgroup. -/
def group (Γ : Subgroup G) (P : SL(2, ℝ)) : Subgroup SL(2, ℝ) :=
  upperPositive ⊓ Γ.comap (projectInFrame P)

def projection (Γ : Subgroup G) (P : SL(2, ℝ)) : group Γ P →* Γ where
  toFun A := ⟨projectInFrame P A, A.property.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' A B := Subtype.ext ((projectInFrame P).map_mul A B)

theorem projection_injective (Γ : Subgroup G) (P : SL(2, ℝ)) :
    Function.Injective (projection Γ P) := by
  intro A B h
  have he : projectInFrame P A = projectInFrame P B := congrArg Subtype.val h
  rw [projectInFrame_eq, projectInFrame_eq] at he
  have hq := (MulAut.conj (project P)).injective he
  rcases sl_mk_eq_sign A B hq with heq | heq
  · exact Subtype.ext heq
  · have h00 := congrArg (fun X : SL(2, ℝ) => X 0 0) heq
    change (A : SL(2, ℝ)) 0 0 = -(B : SL(2, ℝ)) 0 0 at h00
    exact (lt_asymm A.property.1.2 (h00 ▸ neg_lt_zero.mpr B.property.1.2)).elim

theorem discrete (Γ : Subgroup G) [DiscreteTopology Γ] (P : SL(2, ℝ)) :
    DiscreteTopology (group Γ P) := by
  have hc : Continuous (projection Γ P) := by
    apply Continuous.subtype_mk
    change Continuous (fun A : group Γ P => (QuotientGroup.mk (P*(A : SL(2, ℝ))*P⁻¹) : G))
    exact QuotientGroup.continuous_mk.comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hSet : projection Γ P ⁻¹' ({1} : Set Γ) = {1} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← (projection Γ P).map_one]
    exact (projection_injective Γ P).eq_iff
  exact discreteTopology_of_isOpen_singleton_one (hSet ▸ (isOpen_discrete _).preimage hc)

theorem free (Γ : Subgroup G) [IsCancelSMul Γ ℍ] (P : SL(2, ℝ)) :
    IsCancelSMul (group Γ P) ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro A z hz
  apply (projection_injective Γ P)
  rw [map_one]
  apply IsCancelSMul.eq_one_of_smul (g := projection Γ P A) (x := P • z)
  change (P * (A : SL(2, ℝ)) * P⁻¹) • (P • z) = P • z
  rw [mul_smul, inv_smul_smul, mul_smul]
  exact congrArg (P • ·) hz

/-- Freeness rules out an elliptic representative, including at the identity
PSL element, whose only matrix representatives have absolute trace two. -/
theorem abs_trace_ge_two_of_free (Γ : Subgroup G) [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (hA : project A ∈ Γ) : 2 ≤ |Matrix.trace A.val| := by
  by_contra! h
  obtain ⟨z, hz⟩ := WP.V5.Local.NonellipticTraceProof.exists_fixedPoint_of_abs_trace_lt_two A h
  have hEq : (⟨project A, hA⟩ : Γ) = 1 :=
    IsCancelSMul.eq_one_of_smul (show (⟨project A, hA⟩ : Γ) • z = z from hz)
  have hOne : project A = project 1 := by
    rw [map_one]
    exact congrArg (fun b : Γ => (b : G)) hEq
  rcases sl_mk_eq_sign A 1 hOne with hA' | hA' <;>
    rw [hA'] at h <;> norm_num [Matrix.trace_fin_two] at h

/-- Projective commutation lifts to real commutation when the reference
trace is nonzero. Conjugation preserves trace and so cannot change its sign. -/
theorem commute_of_project_commute (A B : SL(2, ℝ))
    (hB : Matrix.trace B.val ≠ 0) (h : Commute (project A) (project B)) :
    Commute A B := by
  have he : project (A*B*A⁻¹) = project B := by
    rw [map_mul, map_mul, map_inv, h.eq]
    group
  rcases sl_mk_eq_sign _ _ he with hc | hc
  · change A*B = B*A
    calc
      A*B = (A*B*A⁻¹)*A := by group
      _ = _ := by rw [hc]
  · have ht := trace_conjugate B A
    rw [hc, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg] at ht
    exact (hB (by linarith)).elim

theorem commute_of_framed_project_commute (P A B : SL(2, ℝ))
    (hB : Matrix.trace B.val ≠ 0) (h : Commute (projectInFrame P A) (projectInFrame P B)) :
    Commute A B := by
  rw [projectInFrame_eq, projectInFrame_eq] at h
  apply commute_of_project_commute A B hB
  change project A*project B = project B*project A
  apply (MulAut.conj (project P)).injective
  simpa only [map_mul] using h.eq

end WP.V5.RootedHolonomy.PositiveFrame

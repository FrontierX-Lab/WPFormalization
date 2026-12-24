import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LocalizedResolventDifference
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! A fixed real inverse provides both Hilbert–Schmidt factors even
after the genuine rank-one pole is removed. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Removing the original pole preserves the fixed real two-sided
resolvent localization. The bracket is regular at the removed pole. -/
theorem reduced_resolvent_fixed_inverse_sandwich
    (A : H →ₗ.[ℂ] H) (z w v : ℂ) (R S Q P : H →L[ℂ] H)
    (hzw : v ≠ w) (hzv : z ≠ v)
    (hRLeft : ∀ x : A.domain, R (A x - z • (x : H)) = (x : H))
    (hSLeft : ∀ x : A.domain, S (A x - w • (x : H)) = (x : H))
    (hRRight : ∀ x, ∃ hx : R x ∈ A.domain, A ⟨R x,hx⟩ - z • R x = x)
    (hSRight : ∀ x, ∃ hx : S x ∈ A.domain, A ⟨S x,hx⟩ - w • S x = x)
    (hDecomp : R = (v - z)⁻¹ • P + Q)
    (hPS : ∀ x, S (P (S x)) = ((v - w) ^ 2)⁻¹ • P x) :
    Q - S = S.comp (((z - w) • 1 + (z - w) ^ 2 • Q - ((v - w) + (z - w)) • P).comp S) := by
  let δ := z - w
  let a := v - w
  let b := v - z
  have ha : a ≠ 0 := sub_ne_zero.mpr hzw
  have hb : b ≠ 0 := sub_ne_zero.mpr hzv.symm
  have hab : b = a - δ := by dsimp only [a,b,δ]; ring
  have hScalar : δ ^ 2 * (b⁻¹ * (a^2)⁻¹) - b⁻¹ = -((a + δ) * (a^2)⁻¹) := by
    field_simp [ha,hb]
    rw [hab]
    ring
  have hForward (x : H) : R x - S x = δ • R (S x) :=
    congrArg (fun T : H →L[ℂ] H => T x) (partial_resolvent_difference A z w R S hRLeft hSRight)
  have hReverse (x : H) : R x - S x = δ • S (R x) := by
    have h := congrArg (fun T : H →L[ℂ] H => -(T x))
      (partial_resolvent_difference A w z S R hSLeft hRRight)
    change -(S x - R x) = -((w-z) • S (R x)) at h
    rwa [neg_sub,← neg_smul,show -(w-z)=δ by dsimp only [δ]; ring] at h
  apply ContinuousLinearMap.ext
  intro x
  have hExpand : R x - S x = δ • S (S x) + δ^2 • S (R (S x)) := by
    rw [hReverse x,show R x = S x + δ • R (S x) by rw [← hForward x]; abel,
      map_add,map_smul,smul_add,smul_smul,pow_two]
  have hPole : R x = b⁻¹ • P x + Q x := congrArg (fun T : H →L[ℂ] H => T x) hDecomp
  have hSP (y : H) : R y = b⁻¹ • P y + Q y :=
    congrArg (fun T : H →L[ℂ] H => T y) hDecomp
  have hSQ : S (R (S x)) = (b⁻¹ * (a^2)⁻¹) • P x + S (Q (S x)) := by
    rw [hSP,map_add,map_smul,hPS,smul_smul]
  change Q x - S x = S ((δ • (1 : H →L[ℂ] H) + δ^2 • Q - (a+δ) • P) (S x))
  calc
    _ = (R x - S x) - b⁻¹ • P x := by rw [hPole]; abel
    _ = (δ • S (S x) + δ^2 • S (Q (S x))) +
        (δ^2 * (b⁻¹ * (a^2)⁻¹) - b⁻¹) • P x := by
      rw [hExpand,hSQ,smul_add,smul_smul,sub_smul (δ^2 * (b⁻¹ * (a^2)⁻¹)) b⁻¹]
      abel
    _ = _ := by
      rw [hScalar,neg_smul]
      change _ = S ((δ • S x + δ^2 • Q (S x)) - (a+δ) • P (S x))
      rw [map_sub,map_add,map_smul,map_smul,map_smul,hPS,smul_smul,sub_eq_add_neg]

section Basis

variable {K I X : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [TopologicalSpace X]

/-- Only genuine diagonal coefficient continuity is needed after a
uniform rectangular Hilbert–Schmidt factorization. -/
theorem varying_reduced_rectangular_trace_continuousOn
    {E : X → Type*} [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℂ (E p)]
    [∀ p, CompleteSpace (E p)] (B : Set X) (e : HilbertBasis I ℂ K)
    (Q S M : ∀ p, E p →L[ℂ] E p) (U : ∀ p, E p →L[ℂ] K)
    (C : ℝ) (hC : 0 ≤ C) (hM : ∀ p ∈ B, ‖M p‖ ≤ C)
    (hSadj : ∀ p ∈ B, (S p).adjoint = S p)
    (hFact : ∀ p ∈ B, Q p - S p = (S p).comp ((M p).comp (S p)))
    (hCont : ∀ j, ContinuousOn (fun p => inner ℂ (e j)
      (U p ((Q p - S p) ((U p).adjoint (e j))))) B)
    (b : I → ℝ) (hb : Summable b)
    (hLoc : ∀ j p, p ∈ B → ‖S p ((U p).adjoint (e j))‖ ^ 2 ≤ b j) :
    ContinuousOn (fun p => ∑' j, inner ℂ (e j)
      (U p ((Q p - S p) ((U p).adjoint (e j))))) B := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let F (j : I) (p : B) := inner ℂ (e j)
    (U p.val ((Q p.val - S p.val) ((U p.val).adjoint (e j))))
  have hBound (j : I) (p : B) : ‖F j p‖ ≤ C * b j := by
    let x := (S p.val) ((U p.val).adjoint (e j))
    have hDiag : F j p = inner ℂ x ((M p.val) x) := by
      dsimp only [F]
      rw [← ContinuousLinearMap.adjoint_inner_left,hFact p.val p.property]
      change inner ℂ ((U p.val).adjoint (e j)) ((S p.val) ((M p.val) x)) = _
      rw [← ContinuousLinearMap.adjoint_inner_left,hSadj p.val p.property]
    rw [hDiag]
    calc
      _ ≤ ‖x‖ * ‖M p.val x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (C * ‖x‖) := mul_le_mul_of_nonneg_left
        (((M p.val).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hM p.val p.property) (norm_nonneg _))) (norm_nonneg _)
      _ = C * ‖x‖ ^ 2 := by ring
      _ ≤ C * b j := mul_le_mul_of_nonneg_left (hLoc j p.val p.property) hC
  exact continuous_tsum (fun j => continuousOn_iff_continuous_domRestrict.mp (hCont j))
    (hb.mul_left C) hBound

/-- The compact localized trace of an analytic regularized operator
family is analytic wherever its two fixed square-summable factors bound it. -/
theorem reduced_rectangular_trace_analyticOnNhd
    (B : Set ℂ) (e : HilbertBasis I ℂ K)
    (Q : ℂ → H →L[ℂ] H) (S : H →L[ℂ] H) (U : H →L[ℂ] K)
    (M : ℂ → H →L[ℂ] H) (hQ : AnalyticOnNhd ℂ Q B)
    (hS : S.adjoint = S)
    (hFact : ∀ z ∈ B, Q z - S = S.comp ((M z).comp S))
    (hBound : ∀ z ∈ B, ∃ C > 0, ∃ r > 0, Metric.ball z r ⊆ B ∧
      ∀ y ∈ Metric.ball z r, ‖M y‖ ≤ C)
    (hLoc : Summable (fun j => ‖S (U.adjoint (e j))‖ ^ 2)) :
    AnalyticOnNhd ℂ (fun z => ∑' j, inner ℂ (e j) (U ((Q z - S) (U.adjoint (e j))))) B := by
  intro z hz
  obtain ⟨C,hC,r,hr,hRB,hM⟩ := hBound z hz
  let F (j : I) (y : ℂ) := inner ℂ (e j) (U ((Q y - S) (U.adjoint (e j))))
  have hF (j : I) : DifferentiableOn ℂ (F j) (Metric.ball z r) := by
    let E := (innerSL ℂ (e j)).comp (U.comp (ContinuousLinearMap.apply ℂ H (U.adjoint (e j))))
    intro w hw
    have hReg : AnalyticAt ℂ (fun y => Q y - S) w := (hQ w (hRB hw)).sub analyticAt_const
    exact ((E.analyticAt _).comp hReg).differentiableAt.differentiableWithinAt
  have hDom (j : I) (y : ℂ) (hy : y ∈ Metric.ball z r) :
      ‖F j y‖ ≤ C * ‖S (U.adjoint (e j))‖ ^ 2 := by
    let x := S (U.adjoint (e j))
    have hDiag : F j y = inner ℂ x (M y x) := by
      dsimp only [F]
      rw [← ContinuousLinearMap.adjoint_inner_left,hFact y (hRB hy)]
      change inner ℂ (U.adjoint (e j)) (S (M y x)) = _
      rw [← ContinuousLinearMap.adjoint_inner_left,hS]
    rw [hDiag]
    calc
      _ ≤ ‖x‖ * ‖M y x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (C * ‖x‖) := mul_le_mul_of_nonneg_left
        (((M y).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg _)))
        (norm_nonneg _)
      _ = _ := by change _ = C * ‖x‖ ^ 2; ring
  have hA := Complex.differentiableOn_tsum_of_summable_norm (hLoc.mul_left C) hF
    Metric.isOpen_ball hDom
  exact hA.analyticOnNhd Metric.isOpen_ball z (Metric.mem_ball_self hr)

end Basis

end WP.V5.Spectral.SchulzeExact

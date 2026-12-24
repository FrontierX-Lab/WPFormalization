import Papers.WP.Proof.Spectral.Huang.AmbientSource.BoundedCompression

/-! Positivity of the printed full and constant-removed diagonals, derived
from the positivity of the realized Borel multiplier on the same L². -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral DetectorProof MeasureTheory

private theorem inner_constant_complement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) (hM : M.adjoint = M) (c u : E) (hc : ‖c‖ = 1)
    (s₀ : ℂ) (hEig : M c = s₀ • c) :
    let Q := (1 : E →L[ℂ] E) - InnerProductSpace.rankOne ℂ c c
    inner ℂ u (M (Q u)) = inner ℂ (Q u) (M (Q u)) := by
  dsimp only
  simp only [sub_apply,one_apply_eq_self,InnerProductSpace.rankOne_apply]
  let p := inner ℂ c u • c
  let q := u-p
  change inner ℂ u (M q) = inner ℂ q (M q)
  have hq : inner ℂ c q = 0 := by
    simp only [q,p,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hc]
    simp
  have hMq : inner ℂ c (M q) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left M, hM, hEig, inner_smul_left, hq, mul_zero]
  have hP : inner ℂ p (M q) = 0 := by simp only [p,inner_smul_left,hMq,mul_zero]
  have hu : u = q+p := (sub_add_cancel u p).symm
  calc
    inner ℂ u (M q) = inner ℂ (q+p) (M q) := congrArg (fun z => inner ℂ z (M q)) hu
    _ = inner ℂ q (M q) := by rw [inner_add_left,hP,add_zero]

theorem constant_complement_selfAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (c : E) : IsSelfAdjoint ((1 : E →L[ℂ] E) - InnerProductSpace.rankOne ℂ c c) := by
  change star ((1 : E →L[ℂ] E) - InnerProductSpace.rankOne ℂ c c) = _
  rw [star_sub,star_one,ContinuousLinearMap.star_eq_adjoint,InnerProductSpace.adjoint_rankOne]

/-- A real self-adjoint spectral multiplier preserves the complement of
its constant mode, including after the same physical cutoff. -/
theorem selfAdjoint_inner_constant_complement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) (hM : IsSelfAdjoint M) (c u : E) (hc : ‖c‖ = 1)
    (s : ℂ) (hEig : M c = s • c) :
    let Q := (1 : E →L[ℂ] E) - InnerProductSpace.rankOne ℂ c c
    inner ℂ u (M (Q u)) = inner ℂ (Q u) (M (Q u)) :=
  inner_constant_complement M hM.adjoint_eq c u hc s hEig

private theorem re_tsum_nonneg_of_pointwise {ι : Type*} (f : ι → ℂ)
    (hf : Summable (fun i => ‖f i‖)) (hNonneg : ∀ i, 0 ≤ (f i).re) :
    0 ≤ (∑' i,f i).re := by
  change 0 ≤ Complex.reCLM (∑' i,f i)
  rw [Complex.reCLM.map_tsum hf.of_norm]
  exact tsum_nonneg hNonneg

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

/-- The full and constant-removed positive multiplier diagonals in J.6
are simultaneously nonnegative. The spectral assumptions are ordinary:
the realized middle multiplier is positive and self-adjoint, and its
value on the normalized constant is its scalar spectral value there. -/
theorem actual_truncation_positive_multiplier_diagonals
    (b : HuangBump) (L : ℝ) (Q : ℕ) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (A.model g n X).surface.area))
    (sqrtMultiplier M : Lp ℂ 2 (A.model g n X).surface.area →L[ℂ]
      Lp ℂ 2 (A.model g n X).surface.area)
    (hY : 1 ≤ truncationHeight L Q)
    (hMass : Summable (fun i => ‖sqrtMultiplier
      (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY (basis i))‖^2))
    (hTrace : (∑' i,‖sqrtMultiplier
      (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY (basis i))‖^2) =
      actualTrace A B W g n hs X b Q 1 L)
    (hM : M.adjoint = M) (s₀ : ℂ)
    (hEig : M (sourceNormalizedConstant A g n X) = s₀ • sourceNormalizedConstant A g n X)
    (hPos : ∀ u, 0 ≤ (inner ℂ u (M u)).re) :
    let S := sqrtMultiplier.comp
      (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY)
    let c := sourceNormalizedConstant A g n X
    let Q₀ := 1 - InnerProductSpace.rankOne ℂ c c
    0 ≤ (∑' i, inner ℂ (basis i) (S.adjoint (M (S (basis i))))).re ∧
    0 ≤ (∑' i, inner ℂ (basis i) (S.adjoint (M (Q₀ (S (basis i)))))).re := by
  dsimp only
  let S := sqrtMultiplier.comp
    (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY)
  let c := sourceNormalizedConstant A g n X
  let Q₀ := 1 - InnerProductSpace.rankOne ℂ c c
  have hc := sourceNormalizedConstant_norm A B g n X hs
  have hAbs := (actual_truncation_bounded_multiplier_diagonal A B W g n hs X
    b L Q basis S M hMass hTrace ‖M‖ le_rfl).1
  have hAbs₀ := (actual_truncation_bounded_removed_multiplier_diagonal A B W g n hs X
    b L Q basis sqrtMultiplier M hY hMass hTrace ‖M‖ le_rfl).1
  constructor
  · apply re_tsum_nonneg_of_pointwise _ hAbs
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hPos _
  · apply re_tsum_nonneg_of_pointwise _ hAbs₀
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hInner : inner ℂ (S (basis i)) (M (Q₀ (S (basis i)))) =
        inner ℂ (Q₀ (S (basis i))) (M (Q₀ (S (basis i)))) :=
      inner_constant_complement M hM c (S (basis i)) hc s₀ hEig
    rw [hInner]
    exact hPos _

end WP.V5.AmbientSpectral

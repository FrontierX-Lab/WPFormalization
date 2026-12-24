import Papers.WP.Proof.Spectral.Huang.AmbientSource.CutoffOperator
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The diagonal estimate behind Huang (5.29) at the original J.6 cutoff.
Only the spectral multiplier realization and the Hilbert--Schmidt mass
identification (5.28) remain as ordinary fixed-surface analytic inputs. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral DetectorProof MeasureTheory

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

/-- The absolute sum of the diagonal of a bounded Borel multiplier sandwich
is at most its multiplier bound times the same truncated positive base trace.
Here `sqrtCutoff` stands for the actual square-root multiplier followed by
the spatial cutoff. Both the full and constant-removed multipliers meet the
same operator norm bound from the Borel functional calculus. -/
theorem actual_truncation_bounded_multiplier_diagonal
    (b : HuangBump) (L : ℝ) (Q : ℕ) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (A.model g n X).surface.area))
    (sqrtCutoff multiplier : (Lp ℂ 2 (A.model g n X).surface.area) →L[ℂ] (Lp ℂ 2 (A.model g n X).surface.area))
    (hMass : Summable (fun i => ‖sqrtCutoff (basis i)‖^2))
    (hTrace : (∑' i,‖sqrtCutoff (basis i)‖^2) = actualTrace A B W g n hs X b Q 1 L)
    (D : ℝ) (hD : ‖multiplier‖ ≤ D) :
    let diagonal := fun i => inner ℂ (basis i)
      (sqrtCutoff.adjoint (multiplier (sqrtCutoff (basis i))))
    Summable (fun i => ‖diagonal i‖) ∧
      (∑' i, ‖diagonal i‖) ≤ D * actualTrace A B W g n hs X b Q 1 L ∧
      |(∑' i, diagonal i).re| ≤ D * actualTrace A B W g n hs X b Q 1 L := by
  dsimp only
  let v := fun i => sqrtCutoff (basis i)
  let f := fun i => inner ℂ (basis i) (sqrtCutoff.adjoint (multiplier (v i)))
  have hPoint (i : ι) : ‖f i‖ ≤ D * ‖v i‖^2 := by
    have hN : ‖multiplier (v i)‖ ≤ D * ‖v i‖ :=
      (multiplier.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    dsimp only [f]
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc
      _ ≤ ‖v i‖ * ‖multiplier (v i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v i‖ * (D * ‖v i‖) := mul_le_mul_of_nonneg_left hN (norm_nonneg _)
      _ = _ := by ring
  have hScaled : Summable (fun i => D * ‖v i‖^2) := hMass.mul_left D
  have hAbs : Summable (fun i => ‖f i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hPoint hScaled
  have hBound : (∑' i,‖f i‖) ≤ D*actualTrace A B W g n hs X b Q 1 L := by
    have h := Summable.tsum_le_tsum hPoint hAbs hScaled
    rw [tsum_mul_left] at h
    exact h.trans_eq (congrArg (D * ·) hTrace)
  exact ⟨hAbs,hBound,(Complex.abs_re_le_norm _).trans
    ((norm_tsum_le_tsum_norm hAbs).trans hBound)⟩

/-- The preceding bounded-multiplier estimate also holds after removal of
the actual normalized constant. The same spatial multiplier and base mass
are used in both estimates. -/
theorem actual_truncation_bounded_removed_multiplier_diagonal
    (b : HuangBump) (L : ℝ) (Q : ℕ) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (A.model g n X).surface.area))
    (sqrtMultiplier multiplier : Lp ℂ 2 (A.model g n X).surface.area →L[ℂ]
      Lp ℂ 2 (A.model g n X).surface.area)
    (hY : 1 ≤ truncationHeight L Q)
    (hMass : Summable (fun i => ‖sqrtMultiplier
      (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY (basis i))‖^2))
    (hTrace : (∑' i,‖sqrtMultiplier
      (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY (basis i))‖^2) =
      actualTrace A B W g n hs X b Q 1 L)
    (D : ℝ) (hD : ‖multiplier‖ ≤ D) :
    let sqrtCutoff := sqrtMultiplier.comp
      (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY)
    let c := sourceNormalizedConstant A g n X
    let diagonal := fun i => inner ℂ (basis i)
      (sqrtCutoff.adjoint (multiplier ((1 - InnerProductSpace.rankOne ℂ c c) (sqrtCutoff (basis i)))))
    Summable (fun i => ‖diagonal i‖) ∧
      (∑' i, ‖diagonal i‖) ≤ D * actualTrace A B W g n hs X b Q 1 L ∧
      |(∑' i, diagonal i).re| ≤ D * actualTrace A B W g n hs X b Q 1 L := by
  dsimp only
  let c := sourceNormalizedConstant A g n X
  let B₀ := multiplier.comp (1 - InnerProductSpace.rankOne ℂ c c)
  have hP := source_constant_complement_opNorm_le_one A B g n X hs
  have hN : ‖B₀‖ ≤ D := by
    apply (multiplier.opNorm_comp_le _).trans
    exact (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans (by simpa only [mul_one] using hD)
  exact actual_truncation_bounded_multiplier_diagonal A B W g n hs X b L Q basis
    (sqrtMultiplier.comp (actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY))
    B₀ hMass hTrace D hN

/-- Removing the normalized constant from the original compression subtracts
its eigenvalue times its exact retained mass. The calculation applies to
every bounded multiplier for which this constant is an eigenvector. -/
theorem actual_constant_removed_diagonal_of_full
    (L : ℝ) (Q : ℕ) (hL : 0 ≤ L)
    (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (A.model g n X).surface.area))
    (multiplier : Lp ℂ 2 (A.model g n X).surface.area →L[ℂ]
      Lp ℂ 2 (A.model g n X).surface.area)
    (tr t : ℝ)
    (hEig : multiplier (sourceNormalizedConstant A g n X) =
      (t : ℂ) • sourceNormalizedConstant A g n X)
    (hFull : let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      HasSum (fun i => inner ℂ (basis i) (χ (multiplier (χ (basis i)))))
        (tr : ℂ)) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let c := sourceNormalizedConstant A g n X
    HasSum (fun i => inner ℂ (basis i)
      (χ (multiplier ((1 - InnerProductSpace.rankOne ℂ c c) (χ (basis i))))))
      ((tr - t * (1 - (n : ℝ) / (surfaceArea g n * truncationHeight L Q)) : ℝ) : ℂ) := by
  dsimp only at hFull ⊢
  let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
  let c := sourceNormalizedConstant A g n X
  let v := truncationConstantVector A B W g n hs X L Q hL
  have hProj (u : Lp ℂ 2 (A.model g n X).surface.area) :
      χ (InnerProductSpace.rankOne ℂ c c (χ u)) = InnerProductSpace.rankOne ℂ v v u :=
    congrArg (fun M : Lp ℂ 2 (A.model g n X).surface.area →L[ℂ]
      Lp ℂ 2 (A.model g n X).surface.area => M u)
      (actual_truncation_constant_projection_operator A B W g n hs X L Q hL hY)
  have hRank := actual_truncation_constant_projection_trace A B W g n hs X L Q hL basis t
  convert hFull.sub hRank using 1
  · funext i
    change inner ℂ (basis i) (χ (multiplier ((1 - InnerProductSpace.rankOne ℂ c c) (χ (basis i))))) =
      inner ℂ (basis i) (χ (multiplier (χ (basis i)))) -
        inner ℂ (basis i) ((t : ℂ) • InnerProductSpace.rankOne ℂ v v (basis i))
    rw [sub_apply,one_apply_eq_self,map_sub,map_sub,inner_sub_right,← hProj]
    congr 1
    have he : multiplier c = (t : ℂ) • c := hEig
    simp only [InnerProductSpace.rankOne_apply,map_smul,he]
    rw [smul_comm (inner ℂ c (χ (basis i))) (t : ℂ)]
  · simp only [Complex.ofReal_sub]

/-- The full physical spectral diagonal and its constant eigenvalue
give exactly the geometric removed trace used by the source estimates. -/
theorem actual_removed_trace_diagonal_of_full
    (b : HuangBump) (L : ℝ) (Q : ℕ) (p : Polynomial ℝ) (hL : 0 ≤ L)
    (hY : 1 ≤ truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 (A.model g n X).surface.area))
    (multiplier : Lp ℂ 2 (A.model g n X).surface.area →L[ℂ]
      Lp ℂ 2 (A.model g n X).surface.area)
    (hEig : multiplier (sourceNormalizedConstant A g n X) =
      (((Polynomial.X*p).eval (huangMultiplierA b) : ℝ) : ℂ) • sourceNormalizedConstant A g n X)
    (hFull : let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
      HasSum (fun i => inner ℂ (basis i) (χ (multiplier (χ (basis i)))))
        ((actualTrace A B W g n hs X b Q p L : ℝ) : ℂ)) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hY
    let c := sourceNormalizedConstant A g n X
    HasSum (fun i => inner ℂ (basis i)
      (χ (multiplier ((1 - InnerProductSpace.rankOne ℂ c c) (χ (basis i))))))
      ((actualRemovedTrace A B W g n hs X b Q p L : ℝ) : ℂ) := by
  have h := actual_constant_removed_diagonal_of_full A B W g n hs X L Q hL hY basis
    multiplier (actualTrace A B W g n hs X b Q p L) ((Polynomial.X*p).eval (huangMultiplierA b))
    hEig hFull
  simpa only [actualRemovedTrace, mul_comm ((Polynomial.X*p).eval (huangMultiplierA b))] using h

end WP.V5.AmbientSpectral

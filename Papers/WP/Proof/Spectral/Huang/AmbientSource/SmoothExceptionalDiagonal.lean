import Papers.WP.Proof.Spectral.Huang.AmbientSource.PhysicalExceptionalSpectralSupport
import Papers.WP.Proof.Spectral.Huang.AmbientSource.Trace

/-! The smooth constant-removed diagonal on the original physical cutoff
sums to the original optional spectral list with its actual retained mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.HuangContinuous WP.V5.Spectral.DetectorProof
open WP.V5.Spectral.ActualTraceReview
open WP.V5.Spectral.FullMultiplicity (ExactIndex)
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.AmbientMultiplicity
open WP.V5.AmbientSpectral Set MeasureTheory ContinuousLinearMap
open scoped UpperHalfPlane MatrixGroups CStarAlgebra InnerProductSpace

namespace WP.V5.Spectral.CriticalMeanProof

private theorem hasSum_cutoff_rankOne_diagonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*} (basis : HilbertBasis ι ℂ E)
    (χ : E →L[ℂ] E) (hχ : IsSelfAdjoint χ) (v : E) (a : ℂ) :
    HasSum (fun i => inner ℂ (basis i) (χ
      ((a • InnerProductSpace.rankOne ℂ v v) (χ (basis i)))))
      (a * (‖χ v‖ ^ 2 : ℝ)) := by
  have hSum := (basis.hasSum_inner_mul_inner (χ v) (χ v)).mul_left a
  rw [inner_self_eq_norm_sq_to_K] at hSum
  rw [Complex.ofReal_pow]
  convert hSum using 1
  funext i
  simp only [smul_apply, InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]
  rw [← adjoint_inner_left χ, hχ.adjoint_eq]

universe u v w
section Ambient

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "Surface" =>
  BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "E" => Lp ℂ 2 (QuotientSurface.area Surface)
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "hGraph" => ActualOperator.closedDifferentialGraph_singleValued Γ

include R in
/-- Every original listed strictly positive exceptional eigenvalue belongs to
the finite actual spectral set. Its nonzero L² mode gives the actual eigenvector. -/
private theorem original_exceptionalEnergy_mem (j : ℕ) (ell : ℝ)
    (hj : S.positiveEigenvalue X j = some ell) (hp : 0 < ell) (hq : ell < 1 / 4) :
    ell ∈ (actualExceptionalEnergySet Γ hGraph).erase 0 := by
  let j' : ExactIndex S X ell := ⟨j, hj⟩
  obtain ⟨x, hx, he⟩ := exactVector_has_actual_preimage A S R B W
    (fun _ _ _ _ => ActualOperator.closedDifferentialGraph_singleValued _) g n hs X ell j'
  have hx₀ : x ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    have hu := (exactVector_orthonormal A S R X ell).1 j'
    rw [← he, norm_zero] at hu
    exact zero_ne_one hu
  apply Finset.mem_erase.mpr
  refine ⟨hp.ne', (mem_actualExceptionalEnergySet Γ hGraph ell).mpr (Or.inr ⟨hp, hq, ?_⟩)⟩
  intro h
  exact hx₀ ((Submodule.mem_bot ℂ).mp (h ▸ hx))

/-- The ambient physical eigenvector gives the original retained mass
by integrating its representative over the signed trace cutoff. -/
private theorem exactVector_cutoff_norm (L : ℝ) (Q : ℕ)
    (hY : 1 ≤ DetectorProof.truncationHeight L Q) (ell : ℝ) (j : ExactIndex S X ell) :
    ‖actualTruncationCutoff A B W g n hs X (DetectorProof.truncationHeight L Q) hY
      (exactVector A S R X ell j)‖ ^ 2 =
      WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j.val := by
  let Y := DetectorProof.truncationHeight L Q
  let C := WP.V5.AmbientSpectral.truncation A B W g n hs X Y
  let f := R.eigenfunction g n X j.val
  let v := exactVector A S R X ell j
  let w := actualTruncationCutoff A B W g n hs X Y hY v
  have hC : MeasurableSet C := (actual_truncation_area A B W g n hs X Y hY).1
  have hw : (w : (Surface).Point → ℂ) =ᵐ[(Surface).area] C.indicator f := by
    filter_upwards [actualTruncationCutoff_coe A B W g n hs X Y hY v,
      exactVector_coe A S R X ell j] with x hx hv
    change w x = C.indicator v x at hx
    rw [hx]
    by_cases h : x ∈ C
    · rwa [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]
  have hInner : inner ℂ w w =
      (WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j.val : ℂ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, ((C.indicator (fun y => Complex.normSq (f y)) x : ℝ) : ℂ)
          ∂(Surface).area := by
        apply integral_congr_ae
        filter_upwards [hw] with x hx
        rw [hx]
        by_cases h : x ∈ C
        · rw [indicator_of_mem h, indicator_of_mem h, RCLike.inner_apply, Complex.mul_conj]
        · simp only [indicator_of_notMem h, inner_zero_left, Complex.ofReal_zero]
      _ = _ := by rw [integral_complex_ofReal, integral_indicator hC]; rfl
  change ‖w‖ ^ 2 = _
  have hReal := congrArg Complex.re hInner
  rw [inner_self_eq_norm_sq_to_K] at hReal
  change (((‖w‖ : ℝ) : ℂ) ^ (2 : ℕ)).re =
    (WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j.val : ℂ).re at hReal
  rwa [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hReal

set_option maxHeartbeats 2200000 in
-- This proof transports the finite spectral sum across several original dependent objects.
/-- The original smooth statistic is the Hilbert diagonal sum after applying
the exact physical cutoff on both sides and removing the original constant. -/
theorem actual_huang_ambient_smooth_removed_diagonal
    (b : HuangBump) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (L : ℝ) (Q : ℕ) (hY : 1 ≤ DetectorProof.truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ E) :
    let χ := actualTruncationCutoff A B W g n hs X (DetectorProof.truncationHeight L Q) hY
    let M := actualHuangBumpOperator A B W g n hs X hn b
    let c := sourceNormalizedConstant A g n X
    HasSum (fun i => inner ℂ (basis i)
      (χ ((cfc (p := IsSelfAdjoint) (fun x : ℝ => x * ξ x) M)
        ((1 - InnerProductSpace.rankOne ℂ c c) (χ (basis i))))))
      (AmbientSpectral.smoothRemovedTrace A B W S R g n hs X b L Q (fun x => x * ξ x) : ℂ) := by
  classical
  intro χ M c
  let Z : E →L[ℂ] E := 1 - InnerProductSpace.rankOne ℂ c c
  let ψ : ℝ → ℝ := fun x => x * ξ x
  let f : ℕ → ℝ := fun j => exceptionalTerm S b X ψ j *
    WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j
  let a : ℝ → ℝ := fun ell => ψ (exceptionalMultiplier b ell)
  let s := (actualExceptionalEnergySet Γ hGraph).erase 0
  let Pj := actualExceptionalProjection A B W g n hs X hn
  have hData (ell : ℝ) (he : ell ∈ s) : 0 < ell ∧ ell < 1 / 4 := by
    have h := (mem_actualExceptionalEnergySet Γ hGraph ell).mp (Finset.mem_of_mem_erase he)
    rcases h with hz | he'
    · exact ((Finset.mem_erase.mp he).1 hz).elim
    · exact ⟨he'.1, he'.2.1⟩
  let F (ell : ℝ) : Finset ℕ := if hq : ell < 1 / 4 then
    (show {j : ℕ | S.positiveEigenvalue X j = some ell}.Finite from
      exactIndex_finite A S R X ell hq).toFinset
    else ∅
  have hF (ell : ℝ) (he : ell ∈ s) (j : ℕ) :
      j ∈ F ell ↔ S.positiveEigenvalue X j = some ell := by
    simp only [F, dite_eq_left (hData ell he).2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hDisj : Set.PairwiseDisjoint (↑s) F := by
    intro ell he η hη hne
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    exact hne (Option.some.inj (((hF ell he j).mp hj).symm.trans ((hF η hη j).mp hj')))
  have hOut (j : ℕ) (hj : j ∉ s.biUnion F) : f j = 0 := by
    cases he : S.positiveEigenvalue X j with
    | none => simp [f, exceptionalTerm, he]
    | some ell =>
      by_cases hlt : 0 < ell ∧ ell < 1 / 4
      · have hMem := original_exceptionalEnergy_mem A B W S R g n hs X j ell he hlt.1 hlt.2
        exact (hj (Finset.mem_biUnion.mpr ⟨ell, hMem, (hF ell hMem j).mpr he⟩)).elim
      · unfold f exceptionalTerm
        rw [he]
        change (if 0 < ell ∧ ell < 1 / 4 then ψ (exceptionalMultiplier b ell) else 0) * _ = 0
        rw [ite_eq_right hlt, zero_mul]
  have hχ := actualTruncationCutoff_selfAdjoint A B W g n hs X
    (DetectorProof.truncationHeight L Q) hY
  have hSingle (ell : ℝ) (he : ell ∈ s) :
      HasSum (fun i => inner ℂ (basis i) (χ (((a ell : ℂ) • Pj ell) (χ (basis i)))))
        (∑ j ∈ F ell, (f j : ℂ)) := by
    let hp := (hData ell he).1
    let hq := (hData ell he).2
    let _ : Finite (ExactIndex S X ell) := exactIndex_finite A S R X ell hq
    let _ := Fintype.ofFinite (ExactIndex S X ell)
    let v := exactVector A S R X ell
    let e : ExactIndex S X ell ≃ ↥(F ell) :=
      Equiv.subtypeEquivRight (fun j => (hF ell he j).symm)
    rw [show (∑ j ∈ F ell, (f j : ℂ)) = ∑ j : ExactIndex S X ell, (f j.val : ℂ) from by
      rw [← Finset.sum_coe_sort]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm]
    have hMass (j : ExactIndex S X ell) : ‖χ (v j)‖ ^ 2 =
        WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j.val :=
      exactVector_cutoff_norm A B W S R g n hs X L Q hY ell j
    have hMode (j : ExactIndex S X ell) :
        HasSum (fun i => inner ℂ (basis i)
          (χ (((a ell : ℂ) • InnerProductSpace.rankOne ℂ (v j) (v j)) (χ (basis i)))))
          (f j.val : ℂ) := by
      have hVal : f j.val = a ell *
          WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j.val := by
        simp only [f, a, exceptionalTerm, j.property, ite_eq_left (hData ell he)]
      have hVal' : (f j.val : ℂ) = (a ell : ℂ) * (‖χ (v j)‖ ^ 2 : ℝ) := by
        rw [hVal, ← hMass j, Complex.ofReal_mul]
      rw [hVal']
      exact hasSum_cutoff_rankOne_diagonal basis χ hχ (v j) (a ell : ℂ)
    have hSum := hasSum_sum (s := Finset.univ) (fun j _ => hMode j)
    dsimp only [Pj]
    rw [actualExceptionalProjection_rankOne A B W g n hs X hn S R ell hp hq]
    convert hSum using 1
    funext i
    simp only [v, Finset.smul_sum, sum_apply, map_sum, inner_sum]
  have hAll := hasSum_sum (s := s) hSingle
  have hTotal :
      (WP.V5.AmbientSpectral.smoothRemovedTrace A B W S R g n hs X b L Q (fun x => x * ξ x) : ℂ) =
      ∑ ell ∈ s, ∑ j ∈ F ell, (f j : ℂ) := by
    change ((∑' j, f j : ℝ) : ℂ) = _
    rw [tsum_eq_sum hOut, Complex.ofReal_sum, Finset.sum_biUnion hDisj]
  rw [hTotal]
  have hOp := actual_huang_smooth_removed_operator A B W g n hs X hn S R b ξ hξ
  change (cfc (p := IsSelfAdjoint) ψ M).comp Z = ∑ ell ∈ s, (a ell : ℂ) • Pj ell at hOp
  convert hAll using 1
  funext i
  change inner ℂ (basis i) (χ (((cfc (p := IsSelfAdjoint) ψ M).comp Z) (χ (basis i)))) = _
  rw [hOp]
  simp only [sum_apply, map_sum, inner_sum]

end Ambient

section Legacy

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "Surface" =>
  BorderedGeometry.surface (AmbientRealization.model (HuangCarrierGeometry.ambient A) g n X)
local notation "E" => Lp ℂ 2 (QuotientSurface.area Surface)
/-- The legacy source diagonal is the same ambient diagonal under the
existing realization adapter. -/
theorem actual_huang_smooth_removed_diagonal
    (b : HuangBump) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ)
    (L : ℝ) (Q : ℕ) (hY : 1 ≤ DetectorProof.truncationHeight L Q) {ι : Type*}
    (basis : HilbertBasis ι ℂ E) :
    let χ := actualTruncationCutoff A.ambient B W g n hs X (DetectorProof.truncationHeight L Q) hY
    let M := actualHuangBumpOperator A.ambient B W g n hs X hn b
    let c := sourceNormalizedConstant A.ambient g n X
    HasSum (fun i => inner ℂ (basis i)
      (χ ((cfc (p := IsSelfAdjoint) (fun x : ℝ => x * ξ x) M)
        ((1 - InnerProductSpace.rankOne ℂ c c) (χ (basis i))))))
      (smoothRemovedTrace A B W S RH g n hs X b L Q (fun x => x * ξ x) : ℂ) := by
  simpa only [WP.V5.AmbientSpectral.smoothRemovedTrace_legacy] using
    actual_huang_ambient_smooth_removed_diagonal A.ambient B W S
      (AmbientSpectralRealization.ofLegacy RH) g n hs X hn b ξ hξ L Q hY basis

end Legacy

end WP.V5.Spectral.CriticalMeanProof

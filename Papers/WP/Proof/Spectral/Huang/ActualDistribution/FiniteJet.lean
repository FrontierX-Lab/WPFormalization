import Papers.WP.Proof.Spectral.Huang.ActualDistribution.Linearity
import Papers.WP.Proof.Spectral.V5CauchyJumpStatements

/-! The original jet bound is a genuine continuous test-function bound.
No continuity/distribution conclusion is an added interface field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualDistribution
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving MeasureTheory Set TopologicalSpace
open scoped Distributions

lemma supported_test_jet_bound (K : Compacts ℝ) (phi : 𝓓_{K}(ℝ, ℝ)) (m : ℕ) (a : ℝ) :
    JetBound m a phi ((Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K) phi) := by
  refine ⟨apply_nonneg _ _, ?_⟩
  intro j hj x _hx
  rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (phi : ℝ → ℝ) x‖ * ∏ _i : Fin j, ‖(1 : ℝ)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ j (phi : ℝ → ℝ) x‖ := by simp
    _ ≤ ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K j phi :=
      ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
    _ ≤ (Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K) phi :=
      Seminorm.le_def.mp (Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K)
        (Finset.mem_Iic.mpr hj)) phi

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
  (E : ActualWeightedExtension G H A b)
include G H A B W D

/-- The actual fixed-n functional is a REAL continuous distribution, with
its original values on all genuine compact smooth tests. -/
theorem actual_fixed_n_distribution_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : Distribution (⊤ : Opens ℝ) ℝ ⊤, ∀ phi : RealTest, T phi = E.functional n phi := by
  let T := TestFunction.mkCLM ℝ (fun phi : RealTest => E.functional n phi)
    (fun phi chi => by
      exact actual_extension_add G H A B W D b E n hn phi chi phi.contDiff chi.contDiff)
    (fun c phi => by
      exact actual_extension_const_mul G H A B W D b E n hn c phi phi.contDiff)
    (fun K hK => ?_)
  exact ⟨T, fun _ => rfl⟩
  have hbound : ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ phi : 𝓓_{K}(ℝ, ℝ),
      ‖E.functional n phi‖ ≤ C * (s.sup fun i => ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K i) phi := by
    refine ⟨Finset.Iic (2*E.exponent+2), E.normConstant*(n+1 : ℝ)^2,
      mul_nonneg E.normConstant_nonneg (sq_nonneg _), ?_⟩
    intro phi
    simpa only [Real.norm_eq_abs] using ActualResponse.actual_extension_jet_bound G H A B W D b E n hn
      phi phi.contDiff _ (supported_test_jet_bound K phi (2*E.exponent+2) (huangMultiplierA b))
  let L := ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
    (fun phi : 𝓓_{K}(ℝ, ℝ) => E.functional n phi)
    (fun phi chi => actual_extension_add G H A B W D b E n hn phi chi phi.contDiff chi.contDiff)
    (fun c phi => actual_extension_const_mul G H A B W D b E n hn c phi phi.contDiff) hbound
  exact L.continuous

end WP.V5.Spectral.ActualDistribution

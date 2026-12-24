import Papers.WP.Proof.Spectral.Cusps.ShortPantsExactCutoffEnergy
import Papers.WP.Proof.Spectral.Cusps.ShortPantsAmbientTrialSpan
import Papers.WP.Proof.Spectral.Cusps.ShortPantsActualSingleWaist
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea

/-! The printed short-pants cutoff argument on the original weak form
domain, including the full span and its mean-zero part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology InnerProductSpace

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory ConvexDomain
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.DenseSpectral

/-- The physical width-one cutoffs have the printed individual energies
and mass lower bounds. Their actual L² span has dimension `k` and
Rayleigh quotient at most `6L`, with at least `k-1` mean-zero directions. -/
theorem original_short_pants_exact_cutoffs_and_spaces (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    {k : ℕ} (v : Fin k → Components Γ F) (hV : Function.Injective v)
    (L : ℝ) (hL : 0 ≤ L) (hShort : L ≤ 1/48) (hLength : ∀ c ∈ F, Classes.length Γ c ≤ L)
    (hType : ∀ i, let z := GlobalFactory.lift Γ F (v i)
      let Q := OriginalBD.borderedGeometry Γ F z (lift_mem Γ F (v i)) hf hs hd
      Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1) :
    let U := fun i => componentImage Γ F (v i)
    let f := fun i (p : OrbitSurface Γ) => min 1 (infDist p (U i)ᶜ)
    let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
    ∃ (c : Fin k → F),
      (∀ i, frontier (U i) = Classes.trace Γ (c i).val) ∧
      (∀ i, weakEnergy Γ (fun p => (f i p : ℂ)) =
        ENNReal.ofReal (Classes.length Γ (c i).val * Real.sinh 1)) ∧
      (∀ i, ENNReal.ofReal (2 * Real.pi - Classes.length Γ (c i).val * Real.sinh 1) ≤
        ∫⁻ p, ENNReal.ofReal (f i p ^ 2) ∂OrbitSurface.area Γ) ∧
      ∃ (hm : ∀ i, MemLp (fun p => (f i p : ℂ)) 2 (OrbitSurface.area Γ))
        (W V : Submodule ℂ (ActualPDE.L2Space Γ)),
        W = LinearMap.range (Fintype.linearCombination ℂ (fun i => (hm i).toLp (fun p => (f i p : ℂ)))) ∧
        FiniteDimensional ℂ W ∧ Module.finrank ℂ W = k ∧
        FiniteDimensional ℂ V ∧ k - 1 ≤ Module.finrank ℂ V ∧ V ≤ W ∧
        V ≤ (ActualOperator.laplacian Γ hG).kerᗮ ∧
        ∀ y ∈ W, ActualDualEnergy.energy Γ hG y ≤ ENNReal.ofReal (6 * L * ‖y‖ ^ 2) := by
  classical
  dsimp only
  let μ := OrbitSurface.area Γ
  let U (i : Fin k) := componentImage Γ F (v i)
  let f (i : Fin k) (p : OrbitSurface Γ) := min 1 (infDist p (U i)ᶜ)
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hf⟩
  let z (i : Fin k) := GlobalFactory.lift Γ F (v i)
  let hz (i : Fin k) := lift_mem Γ F (v i)
  have hBound (i : Fin k) : Nat.card (ConnectedComponents (boundary (pieceGroup Γ F (z i))
      (pieceDomain Γ F (z i)))) = 1 := (hType i).2.2
  choose rawC _q hC _hB hFront _hWaist _hLen using fun i =>
    actual_single_boundary_cut_waist Γ F hs hd (z i) (hz i) (hBound i)
  let c (i : Fin k) : F := ⟨rawC i,hC i⟩
  have hWidth (i : Fin k) : 1 < Real.arsinh
      (1 / Real.sinh (Classes.length Γ (c i).val / 2)) := by
    have hSmall : (1 / 8 : ℝ) ≤ (2 * Real.exp 1)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le
        (show 0 < 2 * Real.exp 1 by positivity)
        (show 2 * Real.exp 1 ≤ 8 by linarith [Real.exp_one_lt_three])
    have hShorter : Classes.length Γ (c i).val < 1 / 8 :=
      ((hLength (c i).val (c i).property).trans hShort).trans_lt (by norm_num)
    have hPos := Classes.length_pos Γ (c i).val
    exact (lt_add_of_pos_left _ (physicalTrimmingRadius_pos _ _ hPos hShorter)).trans
      (physical_trimming_outer_unit_lt_standard _ _ hPos hShorter hSmall)
  have hArea (i : Fin k) : μ (U i) = ENNReal.ofReal (2 * Real.pi) := by
    have hEuler : finiteCutBettiEuler Γ hf F hs hd (z i) (hz i) = -1 := by
      have h := OriginalBD.geometricGenus_euler Γ F (z i) (hz i) hf hs hd
      have hg : OriginalBD.geometricGenus Γ F (z i) (hz i) hf hs hd = 0 := (hType i).1
      have hc : Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass (pieceGroup Γ F (z i))) = 2 :=
        (hType i).2.1
      rw [hg,hc,hBound] at h
      norm_num at h
      exact h
    have hMP := actual_closed_cut_measurePreserving Γ F (z i) (hz i)
    have h := congrArg (fun ν => ν univ) hMP.map_eq
    rw [Measure.map_apply hMP.measurable MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] at h
    have hArea := finiteCut_area_betti_euler Γ hf F hs hd (z i) (hz i)
    rw [hEuler] at hArea
    change canonicalArea (pieceGroup Γ F (z i)) (pieceDomain Γ F (z i)) univ = _ at hArea
    change OrbitSurface.area Γ (ambientComponentImage Γ F (z i)) = _
    rw [← h]
    convert hArea using 1
    norm_num
  have hEnergy (i : Fin k) : weakEnergy Γ (fun p => (f i p : ℂ)) =
      ENNReal.ofReal (Classes.length Γ (c i).val * Real.sinh 1) :=
    actual_short_pants_exact_cutoff_energy Γ F hs hd (v i) (c i) (hBound i) (hFront i) (hWidth i)
  have hMass (i : Fin k) : ENNReal.ofReal (2 * Real.pi - Classes.length Γ (c i).val * Real.sinh 1) ≤
      ∫⁻ p, ENNReal.ofReal (f i p ^ 2) ∂μ :=
    actual_short_pants_exact_cutoff_mass_lower Γ F hs hd (v i) (c i) (hBound i) (hFront i) (hWidth i) (hArea i)
  have hLip (i : Fin k) : LipschitzWith 1 (f i) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using
      (abs_min_sub_min_le_max (1 : ℝ) (infDist p (U i)ᶜ) 1 (infDist q (U i)ᶜ)).trans
        (max_le (by simp) (by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
          (lipschitz_infDist_pt (s := (U i)ᶜ)).dist_le_mul p q))
  have hBd (i : Fin k) (p : OrbitSurface Γ) : 0 ≤ f i p ∧ f i p ≤ 1 :=
    ⟨le_min zero_le_one infDist_nonneg,min_le_left ..⟩
  have hZero (i : Fin k) (p : OrbitSurface Γ) (hp : p ∉ U i) : f i p = 0 := by
    change min 1 (infDist p (U i)ᶜ) = 0
    rw [infDist_zero_of_mem hp,min_eq_right zero_le_one]
  have hSinh : Real.sinh 1 < 3/2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_one_lt_three,Real.exp_pos (-1)]
  have hOneHalf (i : Fin k) : Classes.length Γ (c i).val * Real.sinh 1 ≤ (3/2) * L := by
    calc
      _ ≤ Classes.length Γ (c i).val * (3/2) :=
        mul_le_mul_of_nonneg_left hSinh.le (Classes.length_pos Γ (c i).val).le
      _ = (3/2) * Classes.length Γ (c i).val := mul_comm _ _
      _ ≤ (3/2) * L := mul_le_mul_of_nonneg_left (hLength _ (c i).property) (by norm_num)
  have hMassFive (i : Fin k) : 5 ≤ ∫⁻ p, ENNReal.ofReal (f i p ^ 2) ∂μ := by
    rw [← ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_le_ofReal (by linarith [hOneHalf i,Real.pi_gt_three])).trans (hMass i)
  have hRay (i : Fin k) : weakEnergy Γ (fun p => (f i p : ℂ)) ≤
      ENNReal.ofReal (6*L) * ∫⁻ p, ENNReal.ofReal (f i p ^ 2) ∂μ := by
    rw [hEnergy i]
    have h := hOneHalf i
    calc
      _ ≤ ENNReal.ofReal ((6*L) * 5) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_ofNat]
        exact mul_le_mul' le_rfl (hMassFive i)
  obtain ⟨hm,W,V,hW,hWF,hRank,hVF,hDim,hSub,hPerp,hTrial⟩ :=
    exists_actual_short_pants_ambient_trial_spaces Γ hG U (fun i => (c i).val)
      (fun i => componentImage_open Γ F (v i)) hFront
      (fun i j hne => componentImages_disjoint Γ F (hV.ne hne)) (6*L) (by positivity) f
      hLip hBd hZero hMassFive hRay
  exact ⟨c,hFront,hEnergy,hMass,hm,W,V,hW,hWF,hRank,hVF,hDim,hSub,hPerp,
    fun y hy => (hTrial y hy).1⟩

end WP.V5.Spectral.ShortPantsResidual

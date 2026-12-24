import Papers.WP.Proof.Tight.JointCuspCrown
import Papers.WP.Proof.Tight.JointCuspPeriod
import Papers.WP.Proof.Tight.AllStableGeneratingFunctions
import Papers.WP.Proof.Tight.SeparatingPhysicalKernel
import Papers.WP.Proof.Tight.SeparatingExpectationRates

/-! Tight generating functions on the joint geometric model.
For fixed physical boundary lengths no weighted transform is needed.
The last results identify labelled products for the separating cut kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightActual

open Set Function MeasureTheory External Finset
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments PositiveConvolution BoundaryConvolution TightUnmarked
open CuspGluing CuspDefect CuspWindow

variable {g p k : ℕ}

theorem developed : ¬ Missing g p k := by
  rintro ⟨R, P, E, L, ρ, m, r, y, hs, hm, hy, h⟩
  obtain ⟨b, c, a, S, Q, D, i, j, ι, hb, hc, hN, hA⟩ :=
    CuspCrown.actual L ρ E m r y hs hm hy
  obtain ⟨H, hH, hV⟩ := CuspPeriod.all L ρ ι m b c Q D i j hA hc hN
  exact h ⟨b, c, H, hb, hc, hH, hV⟩

theorem no_block : ¬ CuspObstruction.Blocked g p k :=
  fun h => developed (CuspWindow.obstruction h)

theorem cells (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (k : ℕ)
    (i : Fin p) (J : Finset (Fin k)) : CellIntegral hs L k i J :=
  Classical.byContradiction fun h => no_block (CuspObstruction.from_cell hs L hL i J h)

theorem through (g p k : ℕ) : CellsThrough g p k :=
  fun _ _ k _ _ hs L hL i _ J => cells hs L hL k i J

theorem disintegration (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ObstructionIntegral g p k L :=
  CuspGluing.obstruction (through g p (k + 1)) le_rfl hs L hL

theorem coefficient (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ)
    (hL : ∀ i, 0 ≤ L i) (k : ℕ) :
    tightVolume jointTightRegions g p k L (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) =
      realCoeff (momentTightG jointTheory g p L) k :=
  CuspGluing.coefficient (through g p k) hs L hL

theorem insertion (g p : ℕ) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightGeneratingFunction jointTightRegions g p L (XR Y) =
      tightShiftedPolynomial jointTheory g p Y L :=
  CuspGluing.insertion (through g p) hs L hL Y hY

theorem sum (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    HasSum (fun k : ℕ => tightVolume jointTightRegions g p k L (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) * x ^ k)
      (tightShiftedPolynomial jointTheory g p (inverseY x) L) := by
  obtain ⟨hy, he⟩ := inverseY_branch x hx
  have ht := insertion g p hs _ hy L hL
  rw [he] at ht
  rw [← ht]
  exact joint_tight_series_convergence g p hs L hL x hx

theorem marked_bounds (g p : ℕ) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    1 ≤ tightGeneratingFunction jointTightRegions g p L (XR Y) / markedF jointTheory g p (XR Y) ∧
    tightGeneratingFunction jointTightRegions g p L (XR Y) / markedF jointTheory g p (XR Y) ≤
      ∏ i, boundaryFactor 0 (tightParameterScale Y * L i) := by
  rw [insertion g p hs Y hY L hL]
  exact shifted_stable_bounds jointTheory g p hs Y hY L

theorem bounds (g p : ℕ) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Ico 0 y₀)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    1 ≤ tightGeneratingFunction jointTightRegions g p L (XR Y) /
      shifted jointTheory g (List.replicate p 0) Y ∧
    tightGeneratingFunction jointTightRegions g p L (XR Y) /
      shifted jointTheory g (List.replicate p 0) Y ≤
      ∏ i, boundaryFactor 0 (tightParameterScale Y * L i) := by
  rw [string_flow_proof jointTheory g p hs Y hY]
  exact marked_bounds g p hs Y hY L hL

theorem marked_uniform (p : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → Stable g p → ∀ Y ∈ Ico 0 y₀, ∀ L : Fin p → ℝ,
      (∀ i, 0 ≤ L i) → (∀ i, tightParameterScale Y * L i ≤ B) →
      |tightGeneratingFunction jointTightRegions g p L (XR Y) / (markedF jointTheory g p (XR Y) *
        ∏ i, boundaryFactor 0 (tightParameterScale Y * L i)) - 1| ≤ C / (g : ℝ) := by
  obtain ⟨C, hC, hu⟩ := shifted_stable_uniform_relative_error jointTheory p B hB
  refine ⟨C, hC, ?_⟩
  intro g hg hs Y hY L hL hb
  rw [insertion g p hs Y hY L hL]
  exact hu g hg hs Y hY L hL hb

theorem uniform (p : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → Stable g p → ∀ Y ∈ Ico 0 y₀, ∀ L : Fin p → ℝ,
      (∀ i, 0 ≤ L i) → (∀ i, tightParameterScale Y * L i ≤ B) →
      |tightGeneratingFunction jointTightRegions g p L (XR Y) /
        (shifted jointTheory g (List.replicate p 0) Y *
          ∏ i, boundaryFactor 0 (tightParameterScale Y * L i)) - 1| ≤ C / (g : ℝ) := by
  obtain ⟨C, hC, hu⟩ := marked_uniform p B hB
  refine ⟨C, hC, ?_⟩
  intro g hg hs Y hY L hL hb
  rw [string_flow_proof jointTheory g p hs Y hY]
  exact hu g hg hs Y hY L hL hb

theorem positive_factor (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    (tightGeneratingFunction jointTightRegions g p L x : ℂ) =
      universalV jointTheory x ^ complexity g p * stableFactor jointTheory g p L x := by
  have he : tightGeneratingFunction jointTightRegions g p L x =
      tightShiftedPolynomial jointTheory g p (inverseY x) L := (sum g p hs L hL x hx).tsum_eq
  rw [he]
  exact shifted_stable_factor jointTheory g p hs L x hx

theorem positive_coefficients (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ) :
    ∀ j, 0 ≤ realCoeff (stableFactor jointTheory g p L) j ∧
      (WP.coeff (stableFactor jointTheory g p L) j).im = 0 :=
  stableFactor_real_nonnegative_coefficients jointTheory g p hs L

theorem positive_taylor (g p : ℕ) (L : Fin p → ℝ) (z : ℂ) (hz : ‖z‖ < xCritical) :
    HasSum (fun j => WP.coeff (stableFactor jointTheory g p L) j * z ^ j)
      (stableFactor jointTheory g p L z) :=
  stableFactor_taylor jointTheory g p L z hz

universe u

/-- Compatibility with the alternative kappa-polynomial expansion for any realization. -/
theorem registered_factor (C : HigherKappaRealization.{u} jointTheory)
    (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    (tightGeneratingFunction jointTightRegions g p L x : ℂ) =
      universalV jointTheory x ^ complexity g p * tightPositiveFactor C g p L x := by
  have he : tightGeneratingFunction jointTightRegions g p L x =
      tightShiftedPolynomial jointTheory g p (inverseY x) L := (sum g p hs L hL x hx).tsum_eq
  rw [he, ← momentTightG_ofReal jointTheory g p L x hx]
  exact momentTightG_allStable_positive_factor C g p hs L x (by
    rw [Complex.norm_of_nonneg hx.1]
    exact hx.2)

theorem registered_coefficients (C : HigherKappaRealization.{u} jointTheory)
    (g p : ℕ) (hs : Stable g p) (L : Fin p → ℝ) :
    ∀ j, 0 ≤ realCoeff (tightPositiveFactor C g p L) j ∧
      (WP.coeff (tightPositiveFactor C g p L) j).im = 0 :=
  tightPositiveFactor_real_nonnegative_coefficients C g p hs L

theorem registered_taylor (C : HigherKappaRealization.{u} jointTheory)
    (g p : ℕ) (L : Fin p → ℝ) (z : ℂ) (hz : ‖z‖ < xCritical) :
    HasSum (fun j => WP.coeff (tightPositiveFactor C g p L) j * z ^ j)
      (tightPositiveFactor C g p L z) :=
  tightPositiveFactor_taylor C g p L z hz

open WP.TightSeparating

theorem cut_labeled_coefficient
    {Q : ℕ} (gs ps : Fin Q → ℕ) (hp : ∀ i, 1 ≤ ps i)
    (hs : ∀ i, Stable (gs i) (ps i))
    (L : (i : Fin Q) → Fin (ps i) → ℝ) (hL : ∀ i j, 0 ≤ L i j) (n : ℕ) :
    (∑ a : Fin n → Fin Q, ∏ i,
      tightVolume jointTightRegions (gs i) (ps i) (Critical.cutCuspHistogram a i)
        (L i) (fun _ => 0)) =
      (2 * Real.pi ^ 2) ^ ((∑ i, dimension (gs i) (ps i)) + n) *
        (n.factorial : ℝ) * realCoeff (cutProductG jointTheory gs ps L) n := by
  let P0 : ℝ := 2 * Real.pi ^ 2
  have hP0 : P0 ≠ 0 := by dsimp [P0]; positivity
  have hloc (a : Fin n → Fin Q) (i : Fin Q) :
      tightVolume jointTightRegions (gs i) (ps i) (Critical.cutCuspHistogram a i)
        (L i) (fun _ => 0) =
        P0 ^ (dimension (gs i) (ps i) + Critical.cutCuspHistogram a i) *
          (((Critical.cutCuspHistogram a i).factorial : ℝ) *
            realCoeff (TightMoments.momentTightG jointTheory (gs i) (ps i) (L i))
              (Critical.cutCuspHistogram a i)) := by
    have h : tightVolume jointTightRegions (gs i) (ps i) (Critical.cutCuspHistogram a i)
        (L i) (fun _ => 0) /
          (P0 ^ (dimension (gs i) (ps i) + Critical.cutCuspHistogram a i) *
            ((Critical.cutCuspHistogram a i).factorial : ℝ)) =
        realCoeff (momentTightG jointTheory (gs i) (ps i) (L i))
          (Critical.cutCuspHistogram a i) := by
      exact coefficient _ _ (hs i) (L i) (hL i) _
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hP0) (by positivity))).mp at h
    convert h using 1
    ring
  have hterm (a : Fin n → Fin Q) :
      (∏ i, tightVolume jointTightRegions (gs i) (ps i) (Critical.cutCuspHistogram a i)
        (L i) (fun _ => 0)) =
        P0 ^ ((∑ i, dimension (gs i) (ps i)) + n) *
          (∏ i, ((Critical.cutCuspHistogram a i).factorial : ℝ) *
            realCoeff (TightMoments.momentTightG jointTheory (gs i) (ps i) (L i))
              (Critical.cutCuspHistogram a i)) := by
    simp_rw [hloc]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_add_distrib, Critical.cutCuspHistogram_sum]
  simp_rw [hterm]
  rw [← mul_sum, cut_product_labeled_coefficients jointTheory gs ps hp hs L n]
  dsimp [P0]
  ring

theorem cut_kernel_coefficient
    (g k n : ℕ) (D : MulticurveCutData 0 k)
    (hk : 1 ≤ k) (hg : 2 ≤ g) (hconn : D.ConnectedWithin univ)
    (hs : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (heuler : (∑ i, D.genus i) + k + 1 = g + D.components)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    D.tightCutKernel jointTightRegions (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x /
        ((2 * Real.pi ^ 2) ^ (dimension g 0 + n) * (n.factorial : ℝ)) =
      realCoeff (cutProductG jointTheory D.genus D.boundaryCount
        (D.tightProtectedLengths (fun i => Fin.elim0 i) x)) n / (2 * Real.pi ^ 2) ^ k := by
  have hp := Critical.CutGraphData.boundaryCount_pos D hk hconn
  have hL : ∀ i j, 0 ≤ D.tightProtectedLengths (fun i => Fin.elim0 i) x i j := by
    intro i j
    unfold MulticurveCutData.tightProtectedLengths
    split
    · rename_i q he
      exact Fin.elim0 q.val
    · exact hx _
  have hcounts (a : Fin n → Fin D.components) (i : Fin D.components) :
      D.assignedCount a i = Critical.cutCuspHistogram a i :=
    (Critical.cutCuspHistogram_eq_card a i).symm
  have hkernel : D.tightCutKernel jointTightRegions (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x =
      (∑ a : Fin n → Fin D.components, ∏ i,
        tightVolume jointTightRegions (D.genus i) (D.boundaryCount i)
          (Critical.cutCuspHistogram a i)
          (D.tightProtectedLengths (fun i => Fin.elim0 i) x i) (fun _ => 0)) := by
    unfold MulticurveCutData.tightCutKernel
    apply sum_congr rfl
    intro a ha
    apply prod_congr rfl
    intro i hi
    change tightVolume jointTightRegions (D.genus i) (D.boundaryCount i) (D.assignedCount a i)
      (D.tightProtectedLengths (fun i => Fin.elim0 i) x i) (fun _ => 0) = _
    rw [hcounts]
  rw [hkernel, cut_labeled_coefficient D.genus D.boundaryCount hp hs _ hL n]
  have hdim := tight_cut_dimension_budget g k D hs heuler hg
  have he : dimension g 0 + n = k + ((∑ i, dimension (D.genus i) (D.boundaryCount i)) + n) := by
    omega
  rw [he, pow_add]
  have hP : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem cut_kernel_volume_ratio
    (g k n : ℕ) (D : MulticurveCutData 0 k)
    (hk : 1 ≤ k) (hg : 2 ≤ g) (hconn : D.ConnectedWithin univ)
    (hs : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (heuler : (∑ i, D.genus i) + k + 1 = g + D.components)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    D.tightCutKernel jointTightRegions (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x /
        cuspVolume jointGeometry g n =
      (realCoeff (cutProductG jointTheory D.genus D.boundaryCount
        (D.tightProtectedLengths (fun i => Fin.elim0 i) x)) n / realCoeff (Phi jointTheory g) n) /
          (2 * Real.pi ^ 2) ^ k := by
  have hdim : dimension g n = dimension g 0 + n := by unfold dimension; omega
  have hV : cuspVolume jointGeometry g n =
      ((2 * Real.pi ^ 2) ^ (dimension g 0 + n) * (n.factorial : ℝ)) *
        realCoeff (Phi jointTheory g) n := by
    rw [Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n (by unfold Stable; omega),
      unmarked_realCoeff_volume, hdim]
    field_simp
  rw [hV, div_mul_eq_div_div,
    cut_kernel_coefficient g k n D hk hg hconn hs heuler x hx]
  ring

end WP.V5.GenuineChildCut.TightActual
end

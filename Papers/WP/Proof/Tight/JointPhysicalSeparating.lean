import Papers.WP.Proof.Tight.JointTightGeneratingSeries
import Papers.WP.Proof.Tight.SeparatingPhysicalKernel
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutVolumeBound
import Papers.WP.Proof.Tight.ConnectedOriginal
import Papers.WP.Proof.Tight.SeparatingExpectationRates
import Papers.WP.Proof.Tight.SeparatingActualExpectation

/-! Physical kernels in the joint geometry. Exact normalization on the
coordinate faces and a one-sided coefficient bound throughout the whole
positive orthant, without a weighted transform. The label sums retain the
physical factorials of SeparatingCutKernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.TightSeparating
open Set Filter Finset PositiveConvolution MeasureTheory External TightMoments
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open scoped _root_.Topology BigOperators

theorem joint_cut_labeled_coefficient
    {Q : ℕ} (gs ps : Fin Q → ℕ) (hp : ∀ i, 1 ≤ ps i)
    (hs : ∀ i, Stable (gs i) (ps i))
    (L : (i : Fin Q) → Fin (ps i) → ℝ) (hL : ∀ i j, 0 ≤ L i j) (n : ℕ)
    (hface : n = 0 ∨ L = 0) :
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
      rcases hface with rfl | rfl
      · have he : Critical.cutCuspHistogram a i = 0 := by
          rw [Critical.cutCuspHistogram_eq_card]
          simp
        rw [he]
        exact joint_initial_coefficient _ _ (hs i) (L i) (hL i)
      · exact joint_normalized_cusp_coefficient _ _ _ (hs i)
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

theorem joint_cut_kernel_coefficient
    (g k n : ℕ) (D : MulticurveCutData 0 k)
    (hk : 1 ≤ k) (hg : 2 ≤ g) (hconn : D.ConnectedWithin univ)
    (hs : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (heuler : (∑ i, D.genus i) + k + 1 = g + D.components)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hface : n = 0 ∨ x = 0) :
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
  have hz : n = 0 ∨ D.tightProtectedLengths (fun i => Fin.elim0 i) x = 0 := by
    rcases hface with hn | rfl
    · exact Or.inl hn
    right
    funext i j
    unfold MulticurveCutData.tightProtectedLengths
    split
    · rename_i q _
      exact Fin.elim0 q.val
    · rfl
  rw [hkernel, joint_cut_labeled_coefficient D.genus D.boundaryCount hp hs _ hL n hz]
  have hdim := tight_cut_dimension_budget g k D hs heuler hg
  have he : dimension g 0 + n = k + ((∑ i, dimension (D.genus i) (D.boundaryCount i)) + n) := by
    omega
  rw [he, pow_add]
  have hP : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem joint_cut_kernel_volume_ratio
    (g k n : ℕ) (D : MulticurveCutData 0 k)
    (hk : 1 ≤ k) (hg : 2 ≤ g) (hconn : D.ConnectedWithin univ)
    (hs : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (heuler : (∑ i, D.genus i) + k + 1 = g + D.components)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hface : n = 0 ∨ x = 0) :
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
    joint_cut_kernel_coefficient g k n D hk hg hconn hs heuler x hx hface]
  ring

theorem tight_volume_upper {P : PsiTheory} {G : WeilPeterssonGeometry P}
    (T : TightRegions G) (g p n : ℕ) (hp : 1 ≤ p) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume T g p n L (fun _ => 0) ≤
      Real.exp ((∑ i, L i) / 2) * cuspVolume G g (p + n) := by
  have h : Stable g (p + n) := by unfold Stable at *; omega
  have hl : ∀ i, 0 ≤ Fin.append L (fun _ : Fin n => (0 : ℝ)) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hL j
    · rw [Fin.append_right]
  have hvol : tightVolume T g p n L (fun _ => 0) ≤
      wpVolume G g (p + n) (Fin.append L (fun _ => 0)) :=
    ENNReal.toReal_mono (G.finite_volume _ _ _ h hl) (measure_mono (subset_univ _))
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ h hl] at hvol
  rw [Geometry.cuspVolume_eq_volumeModel P G _ _ h]
  refine hvol.trans ?_
  have he := boundaryVolumeModel_stable_upper P g (p + n) h (by omega) _ hl
  rw [Fin.sum_univ_add] at he
  simpa only [Fin.append_left, Fin.append_right, Finset.sum_const_zero, add_zero] using he

/-- Any genuine tight kernel is bounded by the zero-length kernel
of the joint geometry, multiplied by one exponential per edge. -/
theorem joint_cut_kernel_upper (k n : ℕ) (D : MulticurveCutData 0 k)
    (hk : 1 ≤ k) (hconn : D.ConnectedWithin univ)
    (hs : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    D.tightCutKernel jointTightRegions (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x ≤
      Real.exp (∑ e, x e) *
        D.tightCutKernel jointTightRegions (fun i => Fin.elim0 i) (fun _ : Fin n => 0) 0 := by
  have hp := Critical.CutGraphData.boundaryCount_pos D hk hconn
  have hz : D.tightProtectedLengths (fun i => Fin.elim0 i) 0 = 0 := by
    funext i j
    unfold MulticurveCutData.tightProtectedLengths
    split
    · rename_i q _
      exact Fin.elim0 q.val
    · rfl
  have he : D.tightProtectedLengths (fun i => Fin.elim0 i) x = D.boundaryLengths x := by
    funext i j
    unfold MulticurveCutData.tightProtectedLengths MulticurveCutData.boundaryLengths
    cases (Fintype.equivFin (D.Boundary i)).symm j with
    | inl q => exact Fin.elim0 q.val
    | inr => rfl
  unfold MulticurveCutData.tightCutKernel
  rw [hz, he, mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [← RandomGeometry.multicurve_boundary_exp_product D x, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
  intro i _
  change tightVolume _ _ _ _ _ (fun _ => 0) ≤
    _ * tightVolume jointTightRegions (D.genus i) (D.boundaryCount i)
      (D.assignedCount a i) 0 (fun _ => 0)
  rw [joint_cusp_volume _ _ _ (hs i)]
  exact tight_volume_upper _ _ _ _ (hp i) (hs i) _
    (RandomGeometry.multicurve_boundaryLengths_nonneg D x hx i)

end WP.TightSeparating

end

/-! Tight separating integrals on bounded physical length boxes.
The orbit integration and topology hypotheses are retained. No
weighted or positive-length BZ coefficient formula is assumed. The
normalization and subsequence argument follow SeparatingExpectationRates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.TightSeparating
open Set Filter Finset PositiveConvolution MeasureTheory External TightMoments
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open scoped _root_.Topology BigOperators ENNReal

universe w z
variable {H : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
  {Qgeom : TightGeodesicGeometry jointGeometry jointTightRegions H}
  (A : TightMulticurveTopology.{0, 0, w, z} jointGeometry jointTightRegions H Qgeom)

local notation "P" => jointTheory
local notation "G" => jointGeometry
local notation "T" => jointTightRegions

set_option maxHeartbeats 900000 in
-- Comparing the dependent boundary products unfolds the joint geometry.
theorem joint_zero_kernel_transfer (g k n : ℕ) (hg : 2 ≤ g) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) xCritical) (K C : ℝ) (hK : 0 ≤ K)
    (htransfer : ∀ Q : ℕ, ∀ gs ps : Fin Q → ℕ,
      (∀ i, 1 ≤ ps i) → (∀ i, Stable (gs i) (ps i)) →
      (∑ i, complexity (gs i) (ps i)) = complexity g 0 →
      ∀ L : (i : Fin Q) → Fin (ps i) → ℝ,
      realCoeff (cutProductG P gs ps L) n / realCoeff (Phi P g) n ≤
        K * ((cutProductG P gs ps L (s : ℂ)).re / markedF P g 0 s))
    (hvalue : (∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter
        (fun o => 2 ≤ (A.cut o).components),
        ∏ c, tightShiftedPolynomial P ((A.cut o).genus c) ((A.cut o).boundaryCount c)
          (inverseY s) ((A.cut o).tightProtectedLengths (fun i => Fin.elim0 i) 0 c)) /
        markedF P g 0 s ≤ C * (r (inverseY s)) ^ k / (g : ℝ)) :
    (∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components),
      (A.cut o).tightCutKernel T (fun i => Fin.elim0 i) (fun _ : Fin n => 0) 0) /
      cuspVolume G g n ≤ K * C * (r (inverseY s)) ^ k / ((2 * Real.pi ^ 2) ^ k * (g : ℝ)) := by
  classical
  have hP : 0 < (2 * Real.pi ^ 2) ^ k := by positivity
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components),
        (K * ((cutProductG P (A.cut o).genus (A.cut o).boundaryCount
          ((A.cut o).tightProtectedLengths (fun i => Fin.elim0 i) 0) (s : ℂ)).re /
            markedF P g 0 s)) / (2 * Real.pi ^ 2) ^ k := by
      apply sum_le_sum
      intro o ho
      rw [joint_cut_kernel_volume_ratio g k n (A.cut o) hk hg
        (A.cut_connected o) (A.cut_stable o) (A.cut_euler o) 0 (fun _ => le_rfl) (Or.inr rfl)]
      apply div_le_div_of_nonneg_right _ hP.le
      have hb := Orbit.actual_cut_budgets A hk o
      exact htransfer _ _ _ hb.1 (A.cut_stable o) hb.2.2.1 _
    _ = (K / (2 * Real.pi ^ 2) ^ k) * ((∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter
        (fun o => 2 ≤ (A.cut o).components),
        ∏ c, tightShiftedPolynomial P ((A.cut o).genus c) ((A.cut o).boundaryCount c)
          (inverseY s) ((A.cut o).tightProtectedLengths (fun i => Fin.elim0 i) 0 c)) /
        markedF P g 0 s) := by
      simp_rw [cutProductG_ofReal P _ _ _ s ⟨hs.1.le, hs.2⟩]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div]
      ring
    _ ≤ (K / (2 * Real.pi ^ 2) ^ k) * (C * (r (inverseY s)) ^ k / (g : ℝ)) :=
      mul_le_mul_of_nonneg_left hvalue (div_nonneg hK hP.le)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
-- The orbit envelope specializes several dependent measures and finite sums.
theorem joint_physical_separating_rate
    (I : BuddLionsTightIntegration G T H Qgeom A)
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      0 < cuspVolume G g n → ∀ s ∈ Ioo (0 : ℝ) xCritical,
      ∀ K : ℝ, 0 < K →
      (∀ Q : ℕ, ∀ gs ps : Fin Q → ℕ,
        (∀ i, 1 ≤ ps i) → (∀ i, Stable (gs i) (ps i)) →
        (∑ i, complexity (gs i) (ps i)) = complexity g 0 →
        ∀ L : (i : Fin Q) → Fin (ps i) → ℝ,
        realCoeff (cutProductG P gs ps L) n / realCoeff (Phi P g) n ≤
          K * ((cutProductG P gs ps L (s : ℂ)).re / markedF P g 0 s)) →
      separatingOrbitIntegral T A g k n L0 ≤
        ENNReal.ofReal (K * C / (g : ℝ)) := by
  classical
  obtain ⟨C, hC, N, hvalue⟩ := separating_orbit_tight_value_sum A k hk 0
  let E := Real.exp ((k : ℝ) * L0)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨E * C * (L0 ^ (2 * k) + 1), by positivity, max N 2, ?_⟩
  intro g hg n hV s hs K hK hT
  have hg2 : 2 ≤ g := le_of_max_le_right hg
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0<g by omega)
  have hY := (inverseY_branch s ⟨hs.1.le, hs.2⟩).1
  have hr := r_pos _ hY
  have hv := hvalue g (le_of_max_le_left hg) (inverseY s) hY 0 (by simp)
  rw [(inverseY_branch s ⟨hs.1.le, hs.2⟩).2] at hv
  have hz := joint_zero_kernel_transfer A g k n hg2 hk s hs K C hK.le hT hv
  have hscale : r (inverseY s) ≤ 2 * Real.pi ^ 2 := by
    linarith [Analysis.r_le_pi _ hY, hY.1, sq_nonneg Real.pi]
  have hc : K * C * (r (inverseY s)) ^ k / ((2 * Real.pi ^ 2) ^ k * (g : ℝ)) ≤ K * C / (g : ℝ) := by
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hgpos.le
    exact (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hscale k) (by positivity))
  let U := E * (K * C / (g : ℝ))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hbound : ∀ x ∈ Critical.cutLengthBox k L0,
      (∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components),
        (A.cut o).tightCutKernel T (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x) /
          cuspVolume G g n ≤ U := by
    intro x hx
    have he : Real.exp (∑ e, x e) ≤ E := by
      apply Real.exp_le_exp.mpr
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (sum_le_sum (s := univ) (fun e _ => hx.2 e))
    apply le_trans _ (mul_le_mul_of_nonneg_left (hz.trans hc) hE.le)
    rw [← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ hV.le
    apply sum_le_sum
    intro o _
    apply (joint_cut_kernel_upper k n (A.cut o) hk (A.cut_connected o)
      (A.cut_stable o) x (fun i => hx.1 i)).trans
    exact mul_le_mul_of_nonneg_right he (tight_cut_kernel_nonneg T (A.cut o) 0)
  have hi := separating_orbit_integral_normalized_envelope T A I g k n hg2
    ((univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components))
    L0 U hL0 hU hV hbound
  apply hi.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp [U]
  field_simp
  nlinarith [show 0 < E * C by positivity]

variable (I : BuddLionsTightIntegration G T H Qgeom A)

include I in
theorem joint_physical_separating_integral_tendsto_of_transfer
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (gg nn : ℕ → ℕ) (hg : Tendsto gg atTop atTop)
    (ss : ℕ → ℝ) (hs : ∀ᶠ j in atTop, ss j ∈ Ioo (0 : ℝ) xCritical)
    (K : ℝ) (hK : 0 < K)
    (hT : ∀ᶠ j in atTop, ∀ Q : ℕ, ∀ gs ps : Fin Q → ℕ,
      (∀ i, 1 ≤ ps i) → (∀ i, Stable (gs i) (ps i)) →
      (∑ i, complexity (gs i) (ps i)) = complexity (gg j) 0 →
      ∀ L : (i : Fin Q) → Fin (ps i) → ℝ,
      realCoeff (cutProductG P gs ps L) (nn j) / realCoeff (Phi P (gg j)) (nn j) ≤
        K * ((cutProductG P gs ps L ((ss j : ℝ) : ℂ)).re / markedF P (gg j) 0 (ss j))) :
    Tendsto (fun j => separatingCappedExpectation T A (gg j) k (nn j)
      L0) atTop (𝓝 0) := by
  obtain ⟨C, hC, N, hrate⟩ := joint_physical_separating_rate A I k hk L0 hL0
  have hupper : ∀ᶠ j in atTop,
      separatingCappedExpectation T A (gg j) k (nn j)
        L0 ≤ K * C / (gg j : ℝ) := by
    filter_upwards [hg.eventually_ge_atTop (max N 2), hs, hT,
      hg.eventually (separating_volume_positive_eventually P G)] with j hj hs hT hV
    have hb := hrate (gg j) (le_of_max_le_left hj) (nn j) (hV _) (ss j) hs K hK hT
    have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((min_le_left _ (1 : ℝ≥0∞)).trans hb)
    rw [ENNReal.toReal_ofReal (by positivity)] at hb'
    exact hb'
  exact squeeze_zero' (Eventually.of_forall (fun j => ENNReal.toReal_nonneg)) hupper
    ((tendsto_natCast_atTop_atTop.comp hg).const_div_atTop (K * C))

include I in
theorem joint_physical_separating_integral_tendsto_diverging
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (gg nn : ℕ → ℕ) (hg : Tendsto gg atTop atTop) (hn : Tendsto nn atTop atTop) :
    Tendsto (fun j => separatingCappedExpectation T A (gg j) k (nn j)
      L0) atTop (𝓝 0) := by
  let gg' : ℕ → ℕ := fun j => max 3 (gg j)
  let nn' : ℕ → ℕ := fun j => max 2 (nn j)
  have hg' : Tendsto gg' atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) hg
  have hn' : Tendsto nn' atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) hn
  have hg3 : ∀ j, 3 ≤ gg' j := fun j => le_max_left _ _
  have hg2 : ∀ j, 2 ≤ gg' j := fun j => by have := hg3 j; omega
  have hn2 : ∀ j, 2 ≤ nn' j := fun j => le_max_left _ _
  obtain ⟨K, hK, hT⟩ := separating_coefficient_transfer_unbounded P
  have hlim := joint_physical_separating_integral_tendsto_of_transfer A I k hk L0 hL0 gg' nn' hg'
    (fun j => TightConnected.connectedSaddle (gg' j) (nn' j))
    (Eventually.of_forall (fun j => (TightConnected.connectedSaddle_spec _ _ (hg2 j) (hn2 j)).1))
    K hK (hT gg' nn' hg' hn' hg2 hn2)
  apply hlim.congr'
  filter_upwards [hg.eventually_ge_atTop 3, hn.eventually_ge_atTop 2] with j hj hnj
  simp only [gg', nn', max_eq_right hj, max_eq_right hnj]

include I in
theorem joint_physical_separating_integral_tendsto_fixed
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (n : ℕ) (gg : ℕ → ℕ) (hg : Tendsto gg atTop atTop) :
    Tendsto (fun j => separatingCappedExpectation T A (gg j) k n
      L0) atTop (𝓝 0) := by
  obtain ⟨K, hK, hT⟩ := separating_coefficient_transfer_bounded P n 1 (by norm_num)
  have hh := (Analysis.complexity_real_tendsto_atTop 0).comp hg
  have hs : ∀ᶠ j in atTop, 1 / (complexity (gg j) 0 : ℝ) ∈ Ioo (0 : ℝ) xCritical := by
    filter_upwards [hh.eventually_gt_atTop 0,
      TightConnected.connected_small_weight_eventually (fun j => (complexity (gg j) 0 : ℝ))
        hh 1 (by norm_num)] with j hj hx
    exact ⟨div_pos (by norm_num) hj, hx.2⟩
  apply joint_physical_separating_integral_tendsto_of_transfer A I k hk L0 hL0 gg (fun _ => n) hg
    (fun j => 1 / (complexity (gg j) 0 : ℝ)) hs
    K hK
  filter_upwards [hT gg hg] with j hj
  intro Q gs ps hp hs hsum L
  exact hj Q gs ps hp hs L

include I in
theorem joint_physical_tight_separating_orbit_uniform
    (k : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      separatingOrbitIntegral T A g k n L0 ≤
        ENNReal.ofReal ε := by
  classical
  by_cases hk : k = 0
  · subst k
    intro ε hε
    refine ⟨0, ?_⟩
    intro g hg n
    rw [separatingOrbitIntegral_zero_edges]
    exact zero_le
  have hk1 : 1 ≤ k := by omega
  have hfixed : ∀ n : ℕ, ∀ (gs : ℕ → ℕ) (as : ℕ → Unit), Tendsto gs atTop atTop →
      (∀ j : ℕ, True) → Tendsto (fun j => separatingCappedExpectation T A (gs j) k n
        L0) atTop (𝓝 0) := by
    intro n gs as hg ha
    exact joint_physical_separating_integral_tendsto_fixed A I k hk1 L0 hL0 n gs hg
  have hdiv : ∀ (gs ns : ℕ → ℕ) (as : ℕ → Unit), Tendsto gs atTop atTop →
      Tendsto ns atTop atTop → (∀ j : ℕ, True) →
      Tendsto (fun j => separatingCappedExpectation T A (gs j) k (ns j)
        L0) atTop (𝓝 0) := by
    intro gs ns as hg hn ha
    exact joint_physical_separating_integral_tendsto_diverging A I k hk1 L0 hL0 gs ns hg hn
  have hunif := TightConnected.connected_uniform_of_fixed_and_diverging
    (fun g n (_ : Unit) => separatingCappedExpectation T A g k n
      L0) (fun _ => True) hfixed hdiv
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := hunif δ hδ
  refine ⟨N, ?_⟩
  intro g hg n
  let J := separatingOrbitIntegral T A g k n L0
  have hcap : (min J 1).toReal ≤ δ := by
    have he := hN g hg n () trivial
    rw [abs_of_nonneg (show 0 ≤ separatingCappedExpectation T A g k n _
      from ENNReal.toReal_nonneg)] at he
    exact he
  have hmfin : min J 1 ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
  have hm : min J 1 ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hmfin]
    exact ENNReal.ofReal_le_ofReal hcap
  have hδ1 : ENNReal.ofReal δ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
      ((min_le_right (ε / 2) (1 / 2)).trans_lt (by norm_num))
  have hJ : J < 1 := by
    have hmin : min J 1 < 1 := hm.trans_lt hδ1
    exact (min_lt_iff.mp hmin).resolve_right (lt_irrefl _)
  rw [min_eq_left hJ.le] at hm
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  exact (min_le_left _ _).trans (by linarith)

include I in
theorem joint_separating_uniform_bounded_density (k : ℕ)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (B : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, (n : ℝ) / (g : ℝ) ≤ B →
      separatingOrbitIntegral T A g k n (L0 / tightScale ((n : ℝ) / (g : ℝ))) ≤
        ENNReal.ofReal ε := by
  let a := Real.exp (Real.log (tightScale 0)-2 * B)
  have ha : 0 < a := Real.exp_pos _
  intro ε hε
  obtain ⟨N, hN⟩ := joint_physical_tight_separating_orbit_uniform A I k (L0 / a)
    (div_nonneg hL0 ha.le) ε hε
  refine ⟨N, ?_⟩
  intro g hg n hn
  let t := (n : ℝ) / (g : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hb := TightConnected.tightScale_log_comparison t 0 ht le_rfl
  rw [sub_zero, abs_of_nonneg ht, min_eq_right ht, add_zero, div_one] at hb
  have he : a ≤ tightScale t := by
    conv_rhs => rw [← Real.exp_log (TightConnected.tightScale_pos t ht)]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp hb).1, show t ≤ B from hn]
  exact (separatingOrbitIntegral_mono T A g k n _ _
    (div_le_div_of_nonneg_left hL0 ha he)).trans (hN g hg n)

include I in
/-- The orbit upper bound controls both versions of the expectation on the
original cusp WP probability space, with its original boundary labels. -/
theorem joint_actual_expectation_of_orbit
    (g k n : ℕ) (hg : 2 ≤ g) (ell ε : ℝ) (hε : 0 ≤ ε)
    (hb : separatingOrbitIntegral T A g k n ell ≤ ENNReal.ofReal ε) :
    Integrable (fun X => (actualTightSeparatingCount Qgeom A k ell X : ℝ))
        (wpProbability G g n) ∧
      (∫ X : jointGeometry.Moduli g n (fun _ => 0),
        (actualTightSeparatingCount Qgeom A k ell X : ℝ) ∂wpProbability G g n) ≤ ε ∧
      (∫⁻ X : jointGeometry.Moduli g n (fun _ => 0),
        (actualTightSeparatingCount Qgeom A k ell X : ℝ≥0∞) ∂wpProbability G g n) ≤
        ENNReal.ofReal ε := by
  have hs : Stable g n := by unfold Stable; omega
  have hsg : Stable g 0 := by unfold Stable; omega
  have mp := tightPrefixWpProbability_measurePreserving G g n hs
  have hm := tightSeparatingCount_measurable A I g k n hsg ell
  have hnon : 0 ≤ᵐ[tightPrefixWpProbability G g n]
      (fun X => (tightSeparatingCount Qgeom A k ell X : ℝ)) :=
    Eventually.of_forall (fun _ => Nat.cast_nonneg _)
  rw [← separating_count_integral_eq_orbit T A I g k n hsg ell] at hb
  refine ⟨?_, ?_, ?_⟩
  · apply (mp.integrable_comp_emb (tightCuspMeasurableEquiv G g n).measurableEmbedding).mp
    simp only [actualTightSeparatingCount, Function.comp_def, MeasurableEquiv.symm_apply_apply]
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnon]
    simp only [ENNReal.ofReal_natCast]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  · have he := mp.integral_comp' (fun X => (actualTightSeparatingCount Qgeom A k ell X : ℝ))
    simp only [actualTightSeparatingCount, MeasurableEquiv.symm_apply_apply] at he
    unfold actualTightSeparatingCount
    rw [← he, integral_eq_lintegral_of_nonneg_ae hnon hm.aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hε)
  · have he := mp.lintegral_comp_emb (tightCuspMeasurableEquiv G g n).measurableEmbedding
      (fun X => (actualTightSeparatingCount Qgeom A k ell X : ℝ≥0∞))
    simp only [actualTightSeparatingCount, MeasurableEquiv.symm_apply_apply] at he
    unfold actualTightSeparatingCount
    rw [← he]
    exact hb

include I in
theorem joint_actual_fixed_box (k : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      Integrable (fun X => (actualTightSeparatingCount Qgeom A k L0 X : ℝ))
        (wpProbability G g n) ∧
      (∫ X : jointGeometry.Moduli g n (fun _ => 0),
        (actualTightSeparatingCount Qgeom A k L0 X : ℝ) ∂wpProbability G g n) ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := joint_physical_tight_separating_orbit_uniform A I k L0 hL0 ε hε
  refine ⟨max N 2, ?_⟩
  intro g hg n
  have h := joint_actual_expectation_of_orbit A I g k n (le_of_max_le_right hg)
    L0 ε hε.le (hN g (le_of_max_le_left hg) n)
  exact ⟨h.1, h.2.1⟩

include I in
/-- Scaled separating expectation on the same WP probability space.
Uniform over any fixed bounded density range, including zero. -/
theorem joint_actual_bounded_density (k : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) (B : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, (n : ℝ) / (g : ℝ) ≤ B →
      Integrable (fun X => (actualTightSeparatingCount Qgeom A k
        (L0 / tightScale ((n : ℝ) / (g : ℝ))) X : ℝ)) (wpProbability G g n) ∧
      (∫ X : jointGeometry.Moduli g n (fun _ => 0),
        (actualTightSeparatingCount Qgeom A k (L0 / tightScale ((n : ℝ) / (g : ℝ))) X : ℝ)
          ∂wpProbability G g n) ≤ ε ∧
      (∫⁻ X : jointGeometry.Moduli g n (fun _ => 0),
        (actualTightSeparatingCount Qgeom A k (L0 / tightScale ((n : ℝ) / (g : ℝ))) X : ℝ≥0∞)
          ∂wpProbability G g n) ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := joint_separating_uniform_bounded_density A I k L0 hL0 B ε hε
  refine ⟨max N 2, ?_⟩
  intro g hg n hn
  exact joint_actual_expectation_of_orbit A I g k n (le_of_max_le_right hg) _ ε hε.le
    (hN g (le_of_max_le_left hg) n hn)

open WP.TightConnected

/- Relative-scale estimates as in V5.ShortCurves.Proofs.TightScales.RelativeScale. -/
private lemma joint_saddle_scale_dominates_uniformly :
    ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      tightScale ((n : ℝ) / g) ≤
        2 * tightParameterScale (inverseY (connectedSaddle g n)) := by
  have ht : Tendsto (fun g : ℕ => Real.exp ((36 : ℝ) / g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_natCast_atTop_atTop.const_div_atTop (36 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨max N 3, ?_⟩
  intro g hg n hn
  have hg3 : 3 ≤ g := le_trans (le_max_right _ _) hg
  have hs := (connectedSaddle_spec g n (by omega) hn).1
  have ha : 0 < tightParameterScale (inverseY (connectedSaddle g n)) :=
    tightParameterScale_pos _ (inverseY_branch _ ⟨hs.1.le, hs.2⟩).1
  have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
  have hlog := (abs_le.mp (connectedSaddle_scale_log_bound g n hg3 hn)).1
  have hd : Real.log (tightScale ((n : ℝ) / g)) -
      Real.log (tightParameterScale (inverseY (connectedSaddle g n))) ≤ 36 / (g : ℝ) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hd
  rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha] at hexp
  exact (div_le_iff₀ ha).mp (hexp.trans (hN g (le_trans (le_max_left _ _) hg)).le)

private lemma joint_complexity_zero_cast (g : ℕ) (hg : 2 ≤ g) :
    (complexity g 0 : ℝ) = 2 * (g : ℝ) - 2 := by
  unfold complexity
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma joint_fixed_reference_scale_dominates (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ g : ℕ in atTop,
      tightScale ((n : ℝ) / g) ≤
        2 * tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) := by
  have ht := tight_connected_original_bounded_scale (fun g : ℕ => g) tendsto_id n c hc
  have he := ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with g hratio hg
  rw [joint_complexity_zero_cast g hg] at hratio
  have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
  have hh := (lt_div_iff₀ hb).mp hratio
  linarith

include I in
/-- Both source scales of Appendix F.3. The saddle statement is uniform
on each bounded density range. The fixed-cusp branch has all its original
quantifiers, including arbitrary positive reference weight. -/
theorem joint_separating_source_scales
    (k : ℕ) (L : ℝ) (hL : 0 ≤ L) (B : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) / (g : ℝ) ≤ B →
      (∫⁻ X, (actualTightSeparatingCount Qgeom A k
        (L / tightParameterScale (inverseY (connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability G g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (actualTightSeparatingCount Qgeom A k
          (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability G g n) atTop (𝓝 0)) := by
  constructor
  · obtain ⟨S, hS⟩ := joint_saddle_scale_dominates_uniformly
    intro ε hε
    obtain ⟨N, hN⟩ := joint_separating_uniform_bounded_density A I k (2 * L)
      (by positivity) B ε hε
    refine ⟨max (max N S) 3, ?_⟩
    intro g hg n hn hB
    have hg3 : 3 ≤ g := le_trans (le_max_right _ _) hg
    have hNg : N ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg
    have hSg : S ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg
    have hs := (connectedSaddle_spec g n (by omega) hn).1
    have ha : 0 < tightParameterScale (inverseY (connectedSaddle g n)) :=
      tightParameterScale_pos _ (inverseY_branch _ ⟨hs.1.le, hs.2⟩).1
    have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
    have hlength : L / tightParameterScale (inverseY (connectedSaddle g n)) ≤
        (2 * L) / tightScale ((n : ℝ) / g) := by
      apply (div_le_div_iff₀ ha hb).mpr
      have hh := mul_le_mul_of_nonneg_left (hS g hSg n hn) hL
      nlinarith
    have ht := (separatingOrbitIntegral_mono T A g k n _ _ hlength).trans
      (hN g hNg n hB)
    exact (joint_actual_expectation_of_orbit A I g k n (by omega) _ _ hε.le ht).2.2
  · intro n c hc
    have hscale := joint_fixed_reference_scale_dominates n c hc
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ζ hζ
    by_cases hζtop : ζ = ∞
    · exact Eventually.of_forall (fun _ => hζtop.symm ▸ le_top)
    have hζreal : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
    obtain ⟨N, hN⟩ := joint_separating_uniform_bounded_density A I k (2 * L)
      (by positivity) (n : ℝ) ζ.toReal hζreal
    filter_upwards [eventually_ge_atTop (max N 2), hscale] with g hg hdom
    have hg2 : 2 ≤ g := le_trans (le_max_right _ _) hg
    have hNg : N ≤ g := le_trans (le_max_left _ _) hg
    have hb : 0 < tightScale ((n : ℝ) / g) := tightScale_pos _ (by positivity)
    have ha : 0 < tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) := by
      linarith
    have hlength : L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))) ≤
        (2 * L) / tightScale ((n : ℝ) / g) := by
      apply (div_le_div_iff₀ ha hb).mpr
      have hh := mul_le_mul_of_nonneg_left hdom hL
      nlinarith
    have hB : (n : ℝ) / g ≤ (n : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ g by omega))
    have ht := (separatingOrbitIntegral_mono T A g k n _ _ hlength).trans
      (hN g hNg n hB)
    have hi := (joint_actual_expectation_of_orbit A I g k n hg2 _ _ hζreal.le ht).2.2
    rw [ENNReal.ofReal_toReal hζtop] at hi
    exact hi

end WP.TightSeparating

end

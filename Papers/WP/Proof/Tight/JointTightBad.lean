import Papers.WP.Proof.Tight.JointTightScales
import Papers.WP.Proof.Tight.SpectrumTupleExtensionsMarkedBadMoments

/-! Cusp coefficients for marked bad moments. The connected and separating
arguments below use only the two identities proved for the physical model.
The proofs follow ConnectedOrbitCoefficients, ConnectedOrbitIntegration,
ConnectedOrbitMoments and SpectrumTupleExtensions on this smaller domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.GenuineChildCut.TightBad

open TightConnected External Set Filter Finset MeasureTheory
open scoped _root_.Topology BigOperators ENNReal Pointwise

def Input {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G) : Prop :=
  TightRates.Kernel T ∧ ∀ (g p : ℕ), Stable g p → ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) → ∀ k : ℕ,
    tightVolume T g p k L (fun _ => 0) /
      ((2 * Real.pi ^ 2) ^ (dimension g p + k) * (k.factorial : ℝ)) =
      realCoeff (TightMoments.momentTightG P g p L) k

open WP.TightMoments
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

theorem actual : Input jointTightRegions := ⟨TightScales.kernel, TightActual.coefficient⟩

-- ConnectedOrbitCoefficients
lemma coefficient {P : PsiTheory} {G : WeilPeterssonGeometry P}
    (T : TightRegions G) (hcusp : Input T) (g k n : ℕ)
    (D : MulticurveCutData 0 k) (hc : D.components = 1) (hg : 2 ≤ g)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (heuler : (∑ c, D.genus c) + k + 1 = g + D.components)
    (c : Fin D.components) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    D.tightCutKernel T (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x / cuspVolume G g n =
      (realCoeff (TightMoments.momentTightG P (g - k) (2 * k)
        (connected_cut_boundaryVector k D hc c x)) n / realCoeff (Phi P g) n) / (2 * Real.pi ^ 2) ^
          k := by
  have hL : ∀ j, 0 ≤ D.tightProtectedLengths (fun i => Fin.elim0 i) x c j := by
    intro j
    rw [connected_cut_boundary_length k D hc c x]
    exact hx _
  have hcoeff := hcusp.2 (D.genus c)
    (D.boundaryCount c) (hs c) _ hL n
  rw [connected_cut_genus g k D hc heuler c,
    momentTightG_finCongr P (g - k) _ _ (connected_cut_boundaryCount k D hc c)] at hcoeff
  have hdim := TightSeparating.tight_cut_dimension_budget g k D hs heuler hg
  have hsingle : (∑ i, dimension (D.genus i) (D.boundaryCount i)) =
      dimension (D.genus c) (D.boundaryCount c) := by
    rcases D with ⟨q, gen, cv, ev⟩
    dsimp at hc
    subst q
    have hc0 : c = 0 := Subsingleton.elim _ _
    subst c
    exact Fin.sum_univ_one _
  rw [hsingle] at hdim
  have he : dimension g 0 + n = k + (dimension (D.genus c) (D.boundaryCount c) + n) := by omega
  have hnorm :
      D.tightCutKernel T (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x /
        ((2 * Real.pi ^ 2) ^ (dimension g 0 + n) * (n.factorial : ℝ)) =
      realCoeff (TightMoments.momentTightG P (g - k) (2 * k)
        (connected_cut_boundaryVector k D hc c x)) n / (2 * Real.pi ^ 2) ^ k := by
    rw [connected_cut_kernel_single T k n D hc c x, he, pow_add,
      connected_cut_genus g k D hc heuler c]
    change _ = realCoeff (TightMoments.momentTightG P (g - k) (2 * k)
      (fun j => D.tightProtectedLengths (fun i => Fin.elim0 i) x c
        ((finCongr (connected_cut_boundaryCount k D hc c)).symm j))) n / (2 * Real.pi ^ 2) ^ k
    rw [←hcoeff]
    ring
  have hdn : dimension g n = dimension g 0 + n := by unfold dimension; omega
  have hV : cuspVolume G g n =
      ((2 * Real.pi ^ 2) ^ (dimension g 0 + n) * (n.factorial : ℝ)) * realCoeff (Phi P g) n := by
    rw [Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega),
      TightSeparating.unmarked_realCoeff_volume, hdn]
    field_simp
  rw [hV, div_mul_eq_div_div, hnorm]
  ring

-- ConnectedOrbitIntegration
lemma integration {P : PsiTheory}
    {G : WeilPeterssonGeometry P} (T : TightRegions G) (hcusp : Input T)
    {H : HyperbolicCurveGeometry G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (g k n : ℕ) (hg : 2 ≤ g) (o : A.Orbit g 0 k) (ho : (A.cut o).components = 1)
    (c : Fin (A.cut o).components) (hv : 0 < cuspVolume G g n)
    (I : Fin k → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (B : ℝ) (_hB : 0 ≤ B) (hIB : ∀ i, I i ⊆ Icc (0 : ℝ) B) :
    (∫⁻ X, A.orbitSum o
      ({x : Fin k → ℝ | ∀ i, tightScale ((n : ℝ) / (g : ℝ)) * x i ∈ I i}.indicator (fun _ => 1)) X
      ∂((G.wpMeasure g n (fun _ => 0) univ)⁻¹ •
        G.wpMeasure g (0 + n) (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))) =
    ENNReal.ofReal (∫ x : Fin k → ℝ in {x | ∀ i, x i ∈ I i},
      connectedCutScaledCoefficientDensity P k g n (A.cut o) ho c x) := by
  classical
  let α := tightScale ((n : ℝ) / (g : ℝ))
  let J : Fin k → Set ℝ := fun i => {t | α * t ∈ I i}
  let W : Set (Fin k → ℝ) := {x | ∀ i, x i ∈ J i}
  let V : (Fin k → ℝ) → ℝ := fun x => (A.cut o).tightCutKernel T
    (fun _ : Fin 0 => 0) (fun _ : Fin n => 0) x
  let F := connectedPhysicalCoefficientDensity P k g n (A.cut o) ho c
  have hα : 0 < α := tightScale_pos _ (by positivity)
  have hJ : ∀ i, MeasurableSet (J i) := fun i => (measurable_const.mul measurable_id) (hI i)
  have hW : MeasurableSet W := RandomGeometry.pants_numeric_window_set_measurable k J hJ
  have hJB : ∀ i, J i ⊆ Icc (0 : ℝ) (B / α) := by
    intro i t ht
    have h := hIB i ht
    exact ⟨by nlinarith [h.1], (le_div_iff₀ hα).mpr (by simpa only [mul_comm] using h.2)⟩
  have hW0 : W ⊆ {x : Fin k → ℝ | ∀ i, 0 ≤ x i} := fun x hx i => (hJB i (hx i)).1
  have hrestrict : volume.restrict W =
      (volume.restrict {x : Fin k → ℝ | ∀ i, 0 ≤ x i}).restrict W := by
    rw [Measure.restrict_restrict hW, inter_eq_left.mpr hW0]
  have hFinteg : Integrable F (volume.restrict W) :=
    RandomGeometry.pants_window_integrable_continuous k J (B / α) hJB F
      (connected_physical_coefficient_density_continuous P k g n (A.cut o) ho c)
  have hempty : (fun i : Fin 0 => Fin.elim0 i) = (fun _ => (0 : ℝ)) := funext (fun i => Fin.elim0 i)
  have hVpos (x : Fin k → ℝ) : 0 ≤ V x := by
    simpa only [V, ←hempty] using TightSeparating.tight_cut_kernel_nonneg T (A.cut o) x
  have hFeq (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
      F x = V x / cuspVolume G g n * ∏ i, x i := by
    unfold F connectedPhysicalCoefficientDensity
    rw [←coefficient T hcusp g k n (A.cut o) ho hg
      (A.cut_stable o) (A.cut_euler o) c x hx, hempty]
  have hFnonneg : 0 ≤ᵐ[volume.restrict W] F := by
    filter_upwards [ae_restrict_mem hW] with x hx
    rw [hFeq x (hW0 hx)]
    exact mul_nonneg (div_nonneg (hVpos x) hv.le) (prod_nonneg (fun i _ => hW0 hx i))
  have hm : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (cuspVolume G g n) := by
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ (by unfold Stable; omega) (by simp))).symm
  have hind : (fun x : Fin k → ℝ => W.indicator (fun _ => (1 : ℝ≥0∞)) x *
      ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)) =
      W.indicator (fun x => ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)) := by
    funext x
    by_cases hx : x ∈ W <;> simp [hx]
  have hregion : T.region g 0 n (fun _ => 0) (fun _ => 0) = univ := by
    ext X
    simp [TightRegions.region, tightLocus]
  have hMI : (∫⁻ X, A.orbitSum o (W.indicator (fun _ => 1)) X
      ∂G.wpMeasure g (0 + n) (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0))) =
      ((2 : ℝ≥0∞) ^ k)⁻¹ * ∫⁻ x : Fin k → ℝ in W, ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)
        := by
    calc
      _ = ∫⁻ X in T.region g 0 n (fun _ => 0) (fun _ => 0),
        A.orbitSum o (W.indicator (fun _ => 1)) X
          ∂G.wpMeasure g (0 + n) (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)) := by
            rw [hregion, Measure.restrict_univ]
      _ = _ := by
        rw [MI.orbit_integral o (by unfold Stable; omega) _ _ (fun i => Fin.elim0 i)
          (fun _ => le_rfl) _ (measurable_const.indicator hW), MI.coefficient_connected o ho]
        rw [hind, lintegral_indicator hW, ←hrestrict]
  have hnorm : (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
      (∫⁻ x : Fin k → ℝ in W, ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)) =
        ENNReal.ofReal (∫ x in W, F x) := by
    rw [hm, ←lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by positivity)),
      ofReal_integral_eq_lintegral_ofReal hFinteg hFnonneg]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hW] with x hx
    rw [hFeq x (hW0 hx), ENNReal.ofReal_mul (div_nonneg (hVpos x) hv.le),
      ENNReal.ofReal_div_of_pos hv,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hW0 hx i)]
    simp only [div_eq_mul_inv]
    ring
  rw [lintegral_smul_measure]
  simp only [smul_eq_mul]
  change (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
    (∫⁻ X, A.orbitSum o (W.indicator (fun _ => 1)) X
      ∂G.wpMeasure g (0 + n) (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0))) = _
  rw [hMI]
  rw [mul_left_comm _ _ (∫⁻ x : Fin k → ℝ in W, ENNReal.ofReal (V x) * ∏ i, ENNReal.ofReal (x i)),
    hnorm]
  rw [←connected_physical_scaled_integral P k g n (A.cut o) ho c I,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 : ℝ) ^ k), ENNReal.ofReal_div_of_pos (by
      positivity)]
  simp [W, J, α, F, ENNReal.ofReal_pow]

-- ConnectedOrbitMoments
lemma orbit {P : PsiTheory}
    {G : WeilPeterssonGeometry P} (T : TightRegions G) (hcusp : Input T)
    {H : HyperbolicCurveGeometry G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (I : Fin k → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (B : ℝ) (hB : 0 ≤ B) (hIB : ∀ i, I i ⊆ Icc (0 : ℝ) B) :
    Tendsto (fun j => ∫⁻ X, connectedWindowOrbitSum A (gs j) k (ns j) I X
      ∂connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 (ENNReal.ofReal (∏ i, ∫ t in I i, tightIntensityDensity t))) := by
  classical
  let gs' : ℕ → ℕ := fun j => max (k + 2) (gs j)
  have hgs' : Tendsto gs' atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) hgs
  let os : (j : ℕ) → A.Orbit (gs' j) 0 k := fun j =>
    Classical.choose (connected_orbit_exists_unique A (gs' j) k (by dsimp [gs']; omega)
      (by dsimp [gs']; omega))
  have hos (j : ℕ) : (A.cut (os j)).components = 1 :=
    (Classical.choose_spec (connected_orbit_exists_unique A (gs' j) k
      (by dsimp [gs']; omega) (by dsimp [gs']; omega))).1
  let Ds := fun j => A.cut (os j)
  let cs : (j : ℕ) → Fin (Ds j).components := fun j => (finCongr (hos j)).symm 0
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (connected_cut_scaled_coefficient_integral_tendsto P k gs' ns hgs' Ds hos cs I hI B hB hIB)
  obtain ⟨N, hN⟩ := connected_cusp_volume_positive_eventually P G
  have ht' : Tendsto (fun j => ∫⁻ X, connectedWindowOrbitSum A (gs' j) k (ns j) I X
      ∂connectedCuspProbability G (gs' j) (ns j)) atTop
      (𝓝 (ENNReal.ofReal (∏ i, ∫ t in I i, tightIntensityDensity t))) := by
    apply ht.congr'
    filter_upwards [hgs'.eventually_ge_atTop N] with j hj
    symm
    calc
      _ = ∫⁻ X, A.orbitSum (os j) ((connectedScaledWindow (gs' j) k (ns j) I).indicator (fun _ =>
        1)) X
          ∂connectedCuspProbability G (gs' j) (ns j) := by
        apply lintegral_congr
        intro X
        unfold connectedWindowOrbitSum
        rw [connected_orbit_finset_singleton A (os j) (hos j)]
        simp
      _ = _ := integration T hcusp A MI (gs' j) k (ns j)
        (by dsimp [gs']; omega) (os j) (hos j) (cs j) (hN (gs' j) hj (ns j)) I hI B hB hIB
  apply ht'.congr'
  filter_upwards [hgs.eventually_ge_atTop (k + 2)] with j hj
  have he : gs' j = gs j := max_eq_right hj
  exact congrArg (fun g => ∫⁻ X, connectedWindowOrbitSum A g k (ns j) I X
    ∂connectedCuspProbability G g (ns j)) he

lemma connectedMoment {P : PsiTheory}
    {G : WeilPeterssonGeometry P} (T : TightRegions G) (hcusp : Input T)
    {H : HyperbolicCurveGeometry G} (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (I : Fin k → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (B : ℝ) (hB : 0 ≤ B) (hIB : ∀ i, I i ⊆ Icc (0 : ℝ) B) :
    Tendsto (fun j => ∫⁻ X, (connectedScaledWindowCount Q A (gs j) k (ns j) I X : ℝ≥0∞)
      ∂connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 (ENNReal.ofReal (∏ i, ∫ t in I i, tightIntensityDensity t))) := by
  apply (orbit T hcusp A MI k gs ns hgs I hI B hB hIB).congr'
  filter_upwards [hgs.eventually_ge_atTop 2] with j hj
  apply lintegral_congr
  intro X
  exact (connected_scaled_window_count_eq_orbit_sum Q A (gs j) k (ns j) hj I B hIB X).symm

lemma connectedIntensity {P : PsiTheory}
    {G : WeilPeterssonGeometry P} (T : TightRegions G) (hcusp : Input T)
    {H : HyperbolicCurveGeometry G} (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (I : Fin k → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (B : ℝ) (hB : 0 ≤ B) (hIB : ∀ i, I i ⊆ Icc (0 : ℝ) B) :
    Tendsto (fun j => ∫⁻ X, (connectedScaledWindowCount Q A (gs j) k (ns j) I X : ℝ≥0∞)
      ∂connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 (∏ i, tightIntensity (I i))) := by
  rw [←connected_window_intensity_product k I hI B hIB]
  exact connectedMoment T hcusp Q A MI k gs ns hgs I hI B hB hIB


open WP.Tight WP.Tight.SpectrumTupleExtensions
open scoped NNReal _root_.Classical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {T : TightRegions G} {H : HyperbolicCurveGeometry.{u, v, w} G}

-- SpectrumTupleExtensionsGoodMoments
lemma separating (T : TightRegions G)
    (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (hcusp : Input T) (MI : BuddLionsTightIntegration G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j => ∫⁻ X,
      (TightSeparating.tightSeparatingCount Q A r (B / tightScale ((ns j : ℝ) / (gs j))) X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases he : ε = ∞
  · simp only [he, le_top, eventually_const]
  have hep : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  obtain ⟨N, hN⟩ := TightRates.expectation_uniform T A hcusp.1 MI r B hB ε.toReal hep
  filter_upwards [hgs.eventually_ge_atTop (max N 2)] with j hj
  rw [←prefixProbability_eq_connectedProbability (gs j) (ns j) (by unfold Stable; omega)]
  exact (hN (gs j) (by omega) (ns j)).trans_eq (ENNReal.ofReal_toReal he)

lemma allWindows (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (I : Fin r → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (B : ℝ) (hB : 0 ≤ B) (hIB : ∀ i, I i ⊆ Icc (0 : ℝ) B) :
    Tendsto (fun j => ∫⁻ X, (scaledGoodSetCount Q (gs j) r (ns j) I X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 (∏ i, tightIntensity (I i))) := by
  let C : ℕ → ℝ≥0∞ := fun j => ∫⁻ X,
    (TightConnected.connectedScaledWindowCount Q A (gs j) r (ns j) I X : ℝ≥0∞)
    ∂TightConnected.connectedCuspProbability G (gs j) (ns j)
  let S : ℕ → ℝ≥0∞ := fun j => ∫⁻ X,
    (TightSeparating.tightSeparatingCount Q A r (B / tightScale ((ns j : ℝ) / (gs j))) X : ℝ≥0∞)
    ∂TightConnected.connectedCuspProbability G (gs j) (ns j)
  have hc : Tendsto C atTop (𝓝 (∏ i, tightIntensity (I i))) :=
    connectedIntensity T hcusp Q A MI r gs ns hgs I hI B hB hIB
  have hs : Tendsto S atTop (𝓝 0) := separating T Q A hcusp MI r gs ns hgs B hB
  have hbounds : ∀ᶠ j in atTop,
      C j ≤ (∫⁻ X, (scaledGoodSetCount Q (gs j) r (ns j) I X : ℝ≥0∞)
        ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) ∧
      (∫⁻ X, (scaledGoodSetCount Q (gs j) r (ns j) I X : ℝ≥0∞)
        ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) ≤ C j + S j := by
    filter_upwards [hgs.eventually_ge_atTop 2] with j hj
    have hα : 0 < tightScale ((ns j : ℝ) / (gs j)) := TightConnected.tightScale_pos _ (by
      positivity)
    let W : Fin r → Set ℝ := fun i => (fun l => tightScale ((ns j : ℝ) / (gs j)) * l) ⁻¹' I i
    have hw : ∀ i, ∀ l ∈ W i, l ≤ B / tightScale ((ns j : ℝ) / (gs j)) := by
      intro i l hl
      apply (le_div_iff₀ hα).mpr
      simpa only [mul_comm] using (hIB i hl).2
    have hst : Stable (gs j) 0 := by unfold Stable; omega
    have he (X : TightSurface G (gs j) 0 (ns j) (fun _ => 0) (fun _ => 0)) :
        (TightConnected.connectedScaledWindowCount Q A (gs j) r (ns j) I X : ℝ≥0∞) =
        ∑ o ∈ Finset.univ.filter (fun o : A.Orbit (gs j) 0 r => (A.cut o).components = 1),
          A.orbitSum o ({x | ∀ i, x i ∈ W i}.indicator (fun _ => 1)) X := by
      exact TightConnected.connected_scaled_window_count_eq_orbit_sum Q A (gs j) r (ns j) hj I B
        hIB X
    refine ⟨?_, ?_⟩
    · apply lintegral_mono
      intro X
      dsimp only
      rw [he X]
      exact connected_count_le_good_set_count Q X A W _ hw hst
    · dsimp only [C, S]
      have hm : Measurable (fun X => (TightConnected.connectedScaledWindowCount Q A (gs j) r (ns j)
        I X : ℝ≥0∞)) :=
        TightConnected.connected_scaled_window_count_measurable Q A MI (gs j) r (ns j) hj I hI B hIB
      rw [←lintegral_add_left hm]
      apply lintegral_mono
      intro X
      dsimp only
      rw [he X]
      exact good_set_count_le_connected_add_separating Q X A W _ hw hst
  have hupper := hc.add hs
  simp only [add_zero] at hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hupper
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

-- SpectrumTupleExtensionsShortAugmentedMoments
lemma augmented (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (lo hi : Fin r → ℝ) (hlo : ∀ i, 0 ≤ lo i)
    (B : ℝ) (hB : 0 ≤ B) (hhi : ∀ i, hi i ≤ B) (ε : ℝ) :
    Tendsto (fun j => ∫⁻ X, (scaledShortAugmentedCount Q (gs j) r (ns j) lo hi ε X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 ((∏ i, tightIntensity (Icc (lo i) (hi i))) * tightIntensity (Icc (0 : ℝ) ε))) := by
  let I : Fin (r + 1) → Set ℝ := Fin.snoc (fun j => Icc (lo j) (hi j)) (Icc (0 : ℝ) ε)
  have hI : ∀ i, MeasurableSet (I i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [I, Fin.snoc_last] using (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) ε))
    · simpa only [I, Fin.snoc_castSucc] using (measurableSet_Icc : MeasurableSet (Icc (lo j) (hi
      j)))
  have hIB : ∀ i, I i ⊆ Icc (0 : ℝ) (max B ε) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro t ht
      simp only [I, Fin.snoc_last] at ht
      exact ⟨ht.1, ht.2.trans (le_max_right _ _)⟩
    · intro t ht
      simp only [I, Fin.snoc_castSucc] at ht
      exact ⟨(hlo j).trans ht.1, ht.2.trans ((hhi j).trans (le_max_left _ _))⟩
  have ht := allWindows T hcusp Q A MI (r + 1) gs ns hgs I hI
    (max B ε) (hB.trans (le_max_left _ _)) hIB
  have hprod : (∏ i, tightIntensity (I i)) =
      (∏ i, tightIntensity (Icc (lo i) (hi i))) * tightIntensity (Icc (0 : ℝ) ε) := by
    rw [Fin.prod_univ_castSucc]
    simp only [I, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hprod] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  apply lintegral_congr
  intro X
  exact congrArg (fun q : ℕ => (q : ℝ≥0∞))
    (scaled_short_augmented_count_eq_goodSet X lo hi ε).symm

lemma augmentedConst (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (a B ε : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B) :
    Tendsto (fun j => ∫⁻ X,
      (scaledShortAugmentedCount Q (gs j) r (ns j) (fun _ => a) (fun _ => B) ε X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 (tightIntensity (Icc (0 : ℝ) ε) * tightIntensity (Icc a B) ^ r)) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm] using
    augmented T hcusp Q A MI r gs ns hgs
      (fun _ => a) (fun _ => B) (fun _ => ha) B hB (fun _ => le_rfl) ε

-- SpectrumTupleExtensionsMarkedBadMoments
lemma shifted (T : TightRegions G)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (hcusp : Input T) (MI : BuddLionsTightIntegration G T H Q A)
    (r M : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j => ∑ m : Fin M, ∫⁻ X,
      (TightSeparating.tightSeparatingCount Q A (r + m.val)
        (B / tightScale ((ns j : ℝ) / (gs j))) X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun (m : Fin M) _ => separating T Q A hcusp MI (r + m.val) gs ns hgs B hB)

theorem badLimit (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (D : BuddLionsTightGeometry G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (a B : ℝ) (ha : 0 < a) (haB : a ≤ B) :
    Tendsto (fun j => ∫⁻ X, (scaledMarkedBadCount Q (gs j) r (ns j) a B X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  let : IsLocallyFiniteMeasure tightIntensity :=
    IsLocallyFiniteMeasure.withDensity_ofReal TightConnected.tightIntensityDensity_continuous
  have hK : tightIntensity (Icc a B) ^ r ≠ ∞ :=
    ENNReal.pow_ne_top isCompact_Icc.measure_lt_top.ne
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases hζtop : ζ = ∞
  · simp only [hζtop, le_top, eventually_const]
  have hζp : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
  have hthird : 0 < ζ.toReal / 3 := by positivity
  obtain ⟨ε, he, hea, hsmall⟩ := tight_intensity_small_window_mul_below a ha
    (tightIntensity (Icc a B) ^ r) hK (ENNReal.ofReal (ζ.toReal / 3))
      (ENNReal.ofReal_pos.mpr hthird)
  have htshort := augmentedConst T hcusp Q A MI r gs ns hgs
    a B ε ha.le (ha.trans_le haB).le
  have htsep1 := shifted T Q A hcusp MI r 4 gs ns hgs
    (2 * B + ε) (by have := ha.trans_le haB; positivity)
  have htsep2 := shifted T Q A hcusp MI r
    (⌈2 * B * ((r : ℝ) + 2) / ε⌉₊ + 1) gs ns hgs (B * ((r : ℝ) + 2))
    (by have := ha.trans_le haB; positivity)
  have hgen : ∀ᶠ j in atTop, 2 * B * ((r : ℝ) + 2) / ε + 2 < (gs j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hgs).eventually_gt_atTop _
  filter_upwards [hgs.eventually_ge_atTop 2, hgen,
    htshort.eventually (gt_mem_nhds hsmall),
    htsep1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hthird)),
    htsep2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hthird))]
    with j hj hg hjshort hjsep1 hjsep2
  have hb := scaled_marked_bad_integral_le_short_add_separating Q A D MI
    (g := gs j) (n := ns j) (r := r) hj ε a B he hea haB hg
  apply hb.trans ((add_le_add (add_le_add hjshort.le hjsep1.le) hjsep2.le).trans_eq ?_)
  rw [←ENNReal.ofReal_add hthird.le hthird.le,
    ←ENNReal.ofReal_add (by positivity) hthird.le]
  have heq : (ζ.toReal / 3 + ζ.toReal / 3) + ζ.toReal / 3 = ζ.toReal := by ring
  rw [heq, ENNReal.ofReal_toReal hζtop]


theorem scaled_marked_bad_count_expectation_tendsto_zero
    {J : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
    (Q : TightGeodesicGeometry jointGeometry jointTightRegions J)
    (A : TightMulticurveTopology.{0, 0, w, z} jointGeometry jointTightRegions J Q)
    (MI : BuddLionsTightIntegration jointGeometry jointTightRegions J Q A)
    (D : BuddLionsTightGeometry jointGeometry jointTightRegions J Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (a B : ℝ) (ha : 0 < a) (haB : a ≤ B) :
    Tendsto (fun j => ∫⁻ X, (scaledMarkedBadCount Q (gs j) r (ns j) a B X : ℝ≥0∞)
      ∂connectedCuspProbability jointGeometry (gs j) (ns j)) atTop (𝓝 0) :=
  badLimit jointTightRegions actual Q A MI D r gs ns hgs a B ha haB

end WP.V5.GenuineChildCut.TightBad
end

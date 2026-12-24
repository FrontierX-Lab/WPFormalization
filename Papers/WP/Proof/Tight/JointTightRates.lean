import Papers.WP.Proof.V5.ShortCurves.Proofs.TightScales.ActualOrbit
import Papers.WP.Proof.V5.ShortCurves.Proofs.TightScales.RelativeScale
import Papers.WP.Proof.Tight.SeparatingActualExpectation

/-! Keeping both original source scales with only the physical cut coefficient.
The parameter estimates parallel the original separating proof, specialized
to the kernel used by the actual orbit integral. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.GenuineChildCut.TightRates

open Set Filter Finset MeasureTheory External TightMoments TightSeparating
open scoped _root_.Topology BigOperators ENNReal

def Kernel {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G) : Prop :=
  ∀ (g k n : ℕ) (D : MulticurveCutData 0 k),
    1 ≤ k → 2 ≤ g → D.ConnectedWithin univ →
    (∀ i, Stable (D.genus i) (D.boundaryCount i)) →
    (∑ i, D.genus i) + k + 1 = g + D.components →
    ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      D.tightCutKernel T (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x / cuspVolume G g n =
        (realCoeff (cutProductG P D.genus D.boundaryCount
          (D.tightProtectedLengths (fun i => Fin.elim0 i) x)) n / realCoeff (Phi P g) n) /
            (2 * Real.pi ^ 2) ^ k

lemma transfer {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {T : TightRegions G}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Qgeom : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Qgeom)
    (hKern : Kernel T) (g k n : ℕ) (hg : 2 ≤ g) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) xCritical) (K C : ℝ) (hK : 0 ≤ K)
    (htransfer : ∀ Q : ℕ, ∀ gs ps : Fin Q → ℕ,
      (∀ i, 1 ≤ ps i) → (∀ i, Stable (gs i) (ps i)) →
      (∑ i, complexity (gs i) (ps i)) = complexity g 0 →
      ∀ L : (i : Fin Q) → Fin (ps i) → ℝ,
      realCoeff (cutProductG P gs ps L) n/realCoeff (Phi P g) n ≤
        K*((cutProductG P gs ps L (s : ℂ)).re/markedF P g 0 s))
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hvalue : (∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter
        (fun o => 2 ≤ (A.cut o).components),
        ∏ c, tightShiftedPolynomial P ((A.cut o).genus c) ((A.cut o).boundaryCount c)
          (inverseY s) ((A.cut o).tightProtectedLengths (fun i => Fin.elim0 i) x c)) /
        markedF P g 0 s ≤ C*(r (inverseY s))^k/(g : ℝ)) :
    (∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components),
      (A.cut o).tightCutKernel T (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x) /
      cuspVolume G g n ≤ K*C*(r (inverseY s))^k/((2*Real.pi^2)^k*(g : ℝ)) := by
  classical
  have hP : 0 < (2*Real.pi^2)^k := by positivity
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components),
        (K*((cutProductG P (A.cut o).genus (A.cut o).boundaryCount
          ((A.cut o).tightProtectedLengths (fun i => Fin.elim0 i) x) (s : ℂ)).re/
            markedF P g 0 s))/(2*Real.pi^2)^k := by
      apply sum_le_sum
      intro o ho
      rw [hKern g k n (A.cut o) hk hg
        (A.cut_connected o) (A.cut_stable o) (A.cut_euler o) x hx]
      apply div_le_div_of_nonneg_right _ hP.le
      have hb := Orbit.actual_cut_budgets A hk o
      exact htransfer _ _ _ hb.1 (A.cut_stable o) hb.2.2.1 _
    _ = (K/(2*Real.pi^2)^k)*((∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter
        (fun o => 2 ≤ (A.cut o).components),
        ∏ c, tightShiftedPolynomial P ((A.cut o).genus c) ((A.cut o).boundaryCount c)
          (inverseY s) ((A.cut o).tightProtectedLengths (fun i => Fin.elim0 i) x c)) /
        markedF P g 0 s) := by
      simp_rw [cutProductG_ofReal P _ _ _ s ⟨hs.1.le,hs.2⟩]
      rw [←Finset.sum_div,←Finset.mul_sum,←Finset.sum_div]
      ring
    _ ≤ (K/(2*Real.pi^2)^k)*(C*(r (inverseY s))^k/(g : ℝ)) :=
      mul_le_mul_of_nonneg_left hvalue (div_nonneg hK hP.le)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
-- Expand the dependent multicurve product and its physical kernel in one proof.
lemma rate {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Qgeom : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Qgeom)
    (hKern : Kernel T) (I : BuddLionsTightIntegration G T H Qgeom A)
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      0 < cuspVolume G g n → ∀ s ∈ Ioo (0 : ℝ) xCritical,
      ∀ K : ℝ, 0 < K →
      (∀ Q : ℕ, ∀ gs ps : Fin Q → ℕ,
        (∀ i, 1 ≤ ps i) → (∀ i, Stable (gs i) (ps i)) →
        (∑ i, complexity (gs i) (ps i)) = complexity g 0 →
        ∀ L : (i : Fin Q) → Fin (ps i) → ℝ,
        realCoeff (cutProductG P gs ps L) n/realCoeff (Phi P g) n ≤
          K*((cutProductG P gs ps L (s : ℂ)).re/markedF P g 0 s)) →
      separatingOrbitIntegral T A g k n (L0/tightParameterScale (inverseY s)) ≤
        ENNReal.ofReal (K*C/(g : ℝ)) := by
  classical
  obtain ⟨C,hC,N,hvalue⟩ := separating_orbit_tight_value_sum A k hk L0
  refine ⟨C*(L0^(2*k)+1)/(4:ℝ)^k,by positivity,max N 2,?_⟩
  intro g hg n hV s hs K hK hT
  have hg2 : 2 ≤ g := le_of_max_le_right hg
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hY := (inverseY_branch s ⟨hs.1.le,hs.2⟩).1
  have ha := tightParameterScale_pos _ hY
  have hr := r_pos _ hY
  let U : ℝ := K*C*(r (inverseY s))^k/((2*Real.pi^2)^k*(g : ℝ))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hbound : ∀ x ∈ Critical.cutLengthBox k (L0/tightParameterScale (inverseY s)),
      (∑ o ∈ (univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components),
        (A.cut o).tightCutKernel T (fun i => Fin.elim0 i) (fun _ : Fin n => 0) x)/
          cuspVolume G g n ≤ U := by
    intro x hx
    have hbox : ∀ e, 0 ≤ tightParameterScale (inverseY s)*x e ∧
        tightParameterScale (inverseY s)*x e ≤ L0 := by
      intro e
      refine ⟨mul_nonneg ha.le (hx.1 e),?_⟩
      have he := mul_le_mul_of_nonneg_left (hx.2 e) ha.le
      convert he using 1
      field_simp
    have hv := hvalue g (le_of_max_le_left hg) (inverseY s) hY x hbox
    rw [(inverseY_branch s ⟨hs.1.le,hs.2⟩).2] at hv
    exact transfer A hKern g k n hg2 hk s hs K C hK.le
      hT x (fun e => hx.1 e) hv
  have hi := separating_orbit_integral_normalized_envelope T A I g k n hg2
    ((univ : Finset (A.Orbit g 0 k)).filter (fun o => 2 ≤ (A.cut o).components))
    (L0/tightParameterScale (inverseY s)) U (div_nonneg hL0 ha.le) hU hV hbound
  apply hi.trans
  apply ENNReal.ofReal_le_ofReal
  have he := separating_physical_box_cancellation (inverseY s) hY k (K*C) L0
  change U*(L0/tightParameterScale (inverseY s))^(2*k) ≤ _
  calc
    _ = (K*C*L0^(2*k)/(4:ℝ)^k)/(g : ℝ) := by
      dsimp [U]
      rw [show K*C*r (inverseY s)^k/((2*Real.pi^2)^k*(g : ℝ)) =
        (K*C*r (inverseY s)^k/(2*Real.pi^2)^k)/(g : ℝ) by ring]
      rw [div_mul_eq_mul_div,he]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hgpos.le
      field_simp
      nlinarith [pow_nonneg hL0 (2*k)]

lemma tends {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Qgeom : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Qgeom)
    (hKern : Kernel T) (I : BuddLionsTightIntegration G T H Qgeom A)
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (gg nn : ℕ → ℕ) (hg : Tendsto gg atTop atTop)
    (ss : ℕ → ℝ) (hs : ∀ᶠ j in atTop, ss j ∈ Ioo (0 : ℝ) xCritical)
    (hscale : Tendsto (fun j => tightParameterScale (inverseY (ss j)) /
      tightScale ((nn j : ℝ) / (gg j : ℝ))) atTop (𝓝 1))
    (K : ℝ) (hK : 0 < K)
    (hT : ∀ᶠ j in atTop, ∀ Q : ℕ, ∀ gs ps : Fin Q → ℕ,
      (∀ i, 1 ≤ ps i) → (∀ i, Stable (gs i) (ps i)) →
      (∑ i, complexity (gs i) (ps i)) = complexity (gg j) 0 →
      ∀ L : (i : Fin Q) → Fin (ps i) → ℝ,
      realCoeff (cutProductG P gs ps L) (nn j)/realCoeff (Phi P (gg j)) (nn j) ≤
        K*((cutProductG P gs ps L ((ss j : ℝ) : ℂ)).re/markedF P (gg j) 0 (ss j))) :
    Tendsto (fun j => separatingCappedExpectation T A (gg j) k (nn j)
      (L0/tightScale ((nn j : ℝ)/(gg j : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨C,hC,N,hrate⟩ := rate T A hKern I k hk (2*L0) (by positivity)
  have hupper : ∀ᶠ j in atTop,
      separatingCappedExpectation T A (gg j) k (nn j)
        (L0/tightScale ((nn j : ℝ)/(gg j : ℝ))) ≤ K*C/(gg j : ℝ) := by
    filter_upwards [hg.eventually_ge_atTop (max N 2),hs,hT,
      hg.eventually (separating_volume_positive_eventually P G),
      hscale.eventually (gt_mem_nhds (by norm_num : (1 : ℝ)<2))] with j hj hs hT hV hscale
    have hd := TightConnected.tightScale_pos ((nn j : ℝ)/(gg j : ℝ)) (by positivity)
    have ha := tightParameterScale_pos _ (inverseY_branch _ ⟨hs.1.le,hs.2⟩).1
    have hα : tightParameterScale (inverseY (ss j)) ≤
        2*tightScale ((nn j : ℝ)/(gg j : ℝ)) :=
      (div_le_iff₀ hd).mp hscale.le
    have hell : L0/tightScale ((nn j : ℝ)/(gg j : ℝ)) ≤
        (2*L0)/tightParameterScale (inverseY (ss j)) := by
      apply (div_le_div_iff₀ hd ha).mpr
      nlinarith [mul_le_mul_of_nonneg_left hα hL0]
    have hb := (separatingOrbitIntegral_mono T A (gg j) k (nn j) _ _ hell).trans
      (hrate (gg j) (le_of_max_le_left hj) (nn j) (hV _) (ss j) hs K hK hT)
    have hb' := ENNReal.toReal_mono (by exact ENNReal.ofReal_ne_top)
      ((min_le_left _ (1 : ℝ≥0∞)).trans hb)
    rw [ENNReal.toReal_ofReal (by positivity)] at hb'
    exact hb'
  exact squeeze_zero' (Eventually.of_forall (fun j => ENNReal.toReal_nonneg)) hupper
    ((tendsto_natCast_atTop_atTop.comp hg).const_div_atTop (K*C))



lemma diverging {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Qgeom : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Qgeom)
    (hKern : Kernel T) (I : BuddLionsTightIntegration G T H Qgeom A)
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (gg nn : ℕ → ℕ) (hg : Tendsto gg atTop atTop) (hn : Tendsto nn atTop atTop) :
    Tendsto (fun j => separatingCappedExpectation T A (gg j) k (nn j)
      (L0/tightScale ((nn j : ℝ)/(gg j : ℝ)))) atTop (𝓝 0) := by
  let gg' : ℕ → ℕ := fun j => max 3 (gg j)
  let nn' : ℕ → ℕ := fun j => max 2 (nn j)
  have hg' : Tendsto gg' atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) hg
  have hn' : Tendsto nn' atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) hn
  have hg3 : ∀ j, 3 ≤ gg' j := fun j => le_max_left _ _
  have hg2 : ∀ j, 2 ≤ gg' j := fun j => by have := hg3 j; omega
  have hn2 : ∀ j, 2 ≤ nn' j := fun j => le_max_left _ _
  obtain ⟨K,hK,hT⟩ := separating_coefficient_transfer_unbounded P
  have hlim := tends T A hKern I k hk L0 hL0 gg' nn' hg'
    (fun j => TightConnected.connectedSaddle (gg' j) (nn' j))
    (Eventually.of_forall (fun j => (TightConnected.connectedSaddle_spec _ _ (hg2 j) (hn2 j)).1))
    (TightConnected.connectedSaddle_scale_ratio_tendsto gg' nn' hg' hg3 hn2)
    K hK (hT gg' nn' hg' hn' hg2 hn2)
  apply hlim.congr'
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 2] with j hj hnj
  simp only [gg',nn',max_eq_right hj,max_eq_right hnj]

lemma fixed {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Qgeom : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Qgeom)
    (hKern : Kernel T) (I : BuddLionsTightIntegration G T H Qgeom A)
    (k : ℕ) (hk : 1 ≤ k) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (n : ℕ) (gg : ℕ → ℕ) (hg : Tendsto gg atTop atTop) :
    Tendsto (fun j => separatingCappedExpectation T A (gg j) k n
      (L0/tightScale ((n : ℝ)/(gg j : ℝ)))) atTop (𝓝 0) := by
  obtain ⟨K,hK,hT⟩ := separating_coefficient_transfer_bounded P n 1 (by norm_num)
  have hh := (Analysis.complexity_real_tendsto_atTop 0).comp hg
  have hs : ∀ᶠ j in atTop, 1/(complexity (gg j) 0 : ℝ) ∈ Ioo (0 : ℝ) xCritical := by
    filter_upwards [hh.eventually_gt_atTop 0,
      TightConnected.connected_small_weight_eventually (fun j => (complexity (gg j) 0 : ℝ))
        hh 1 (by norm_num)] with j hj hx
    exact ⟨div_pos (by norm_num) hj,hx.2⟩
  apply tends T A hKern I k hk L0 hL0 gg (fun _ => n) hg
    (fun j => 1/(complexity (gg j) 0 : ℝ)) hs
    (TightConnected.connected_bounded_poisson_scale_ratio_tendsto gg hg n 1 (by norm_num)) K hK
  filter_upwards [hT gg hg] with j hj
  intro Q gs ps hp hs hsum L
  exact hj Q gs ps hp hs L

lemma orbit_uniform {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Qgeom : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Qgeom)
    (hKern : Kernel T) (I : BuddLionsTightIntegration G T H Qgeom A)
    (k : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      separatingOrbitIntegral T A g k n (L0/tightScale ((n : ℝ)/(g : ℝ))) ≤
        ENNReal.ofReal ε := by
  classical
  by_cases hk : k=0
  · subst k
    intro ε hε
    refine ⟨0,?_⟩
    intro g hg n
    rw [separatingOrbitIntegral_zero_edges]
    exact zero_le
  have hk1 : 1 ≤ k := by omega
  have hfixed : ∀ n : ℕ, ∀ (gs : ℕ → ℕ) (as : ℕ → Unit), Tendsto gs atTop atTop →
      (∀ j : ℕ, True) → Tendsto (fun j => separatingCappedExpectation T A (gs j) k n
        (L0/tightScale ((n : ℝ)/(gs j : ℝ)))) atTop (𝓝 0) := by
    intro n gs as hg ha
    exact fixed T A hKern I k hk1 L0 hL0 n gs hg
  have hdiv : ∀ (gs ns : ℕ → ℕ) (as : ℕ → Unit), Tendsto gs atTop atTop →
      Tendsto ns atTop atTop → (∀ j : ℕ, True) →
      Tendsto (fun j => separatingCappedExpectation T A (gs j) k (ns j)
        (L0/tightScale ((ns j : ℝ)/(gs j : ℝ)))) atTop (𝓝 0) := by
    intro gs ns as hg hn ha
    exact diverging T A hKern I k hk1 L0 hL0 gs ns hg hn
  have hunif := TightConnected.connected_uniform_of_fixed_and_diverging
    (fun g n (_ : Unit) => separatingCappedExpectation T A g k n
      (L0/tightScale ((n : ℝ)/(g : ℝ)))) (fun _ => True) hfixed hdiv
  intro ε hε
  let δ : ℝ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N,hN⟩ := hunif δ hδ
  refine ⟨N,?_⟩
  intro g hg n
  let J := separatingOrbitIntegral T A g k n (L0/tightScale ((n : ℝ)/(g : ℝ)))
  have hcap : (min J 1).toReal ≤ δ := by
    have he := hN g hg n () trivial
    rw [abs_of_nonneg (show 0 ≤ separatingCappedExpectation T A g k n _ from
      ENNReal.toReal_nonneg)] at he
    exact he
  have hmfin : min J 1 ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
  have hm : min J 1 ≤ ENNReal.ofReal δ := by
    rw [←ENNReal.ofReal_toReal hmfin]
    exact ENNReal.ofReal_le_ofReal hcap
  have hδ1 : ENNReal.ofReal δ < 1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
      ((min_le_right (ε/2) (1/2)).trans_lt (by norm_num))
  have hJ : J < 1 := by
    have hmin : min J 1 < 1 := hm.trans_lt hδ1
    exact (min_lt_iff.mp hmin).resolve_right (lt_irrefl _)
  rw [min_eq_left hJ.le] at hm
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  exact (min_le_left _ _).trans (by linarith)

theorem expectation_uniform {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (hKern : Kernel T) (I : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ X, (tightSeparatingCount Q A k (L0/tightScale ((n : ℝ)/(g : ℝ))) X : ℝ≥0∞)
        ∂tightPrefixWpProbability G g n) ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := orbit_uniform T A hKern I k L0 hL0 ε hε
  refine ⟨max N 2,?_⟩
  intro g hg n
  rw [separating_count_integral_eq_orbit T A I g k n (by unfold Stable;omega)]
  exact hN g (le_of_max_le_left hg) n

theorem actual_uniform {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (hKern : Kernel T) (I : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      (∫⁻ X : G.Moduli g n (fun _ => 0),
        (actualTightSeparatingCount Q A k (L0/tightScale ((n : ℝ)/(g : ℝ))) X : ℝ≥0∞)
        ∂wpProbability G g n) ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := expectation_uniform T A hKern I k L0 hL0 ε hε
  refine ⟨max N 2,?_⟩
  intro g hg n
  have hs : Stable g n := by unfold Stable;omega
  have mp := tightPrefixWpProbability_measurePreserving G g n hs
  have he := mp.lintegral_comp_emb (tightCuspMeasurableEquiv G g n).measurableEmbedding
    (fun X => (actualTightSeparatingCount Q A k (L0/tightScale ((n : ℝ)/(g : ℝ))) X : ℝ≥0∞))
  simp only [actualTightSeparatingCount,MeasurableEquiv.symm_apply_apply] at he
  unfold actualTightSeparatingCount
  rw [←he]
  exact hN g (le_of_max_le_left hg) n

open WP.TightConnected WP.V5.Stage1.ShortTightScales

theorem source_scales {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} (T : TightRegions G)
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Q : TightGeodesicGeometry G T H}
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (hKern : Kernel T) (MI : BuddLionsTightIntegration G T H Q A)
    (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      (∫⁻ X, (actualTightSeparatingCount Q A k
        (L / tightParameterScale (inverseY (connectedSaddle g n))) X : ℝ≥0∞)
        ∂wpProbability G g n) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ => ∫⁻ X,
        (actualTightSeparatingCount Q A k
          (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2)))) X : ℝ≥0∞)
          ∂wpProbability G g n) atTop (𝓝 0)) := by
  constructor
  · obtain ⟨S, hS⟩ := saddle_scale_dominates_uniformly
    intro ε hε
    obtain ⟨N, hN⟩ := actual_uniform T A hKern MI k (2 * L)
      (by positivity) ε hε
    refine ⟨max (max N S) 3, ?_⟩
    intro g hg n hn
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
    exact (actual_separating_lintegral_mono T A MI g k n (by omega) _ _ hlength).trans
      (hN g hNg n)
  · intro n c hc
    have hscale := fixed_reference_scale_dominates n c hc
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ζ hζ
    by_cases hζtop : ζ = ∞
    · exact Eventually.of_forall (fun _ => hζtop.symm ▸ le_top)
    have hζreal : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
    obtain ⟨N, hN⟩ := actual_uniform T A hKern MI k (2 * L)
      (by positivity) ζ.toReal hζreal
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
    calc
      _ ≤ ∫⁻ X, (actualTightSeparatingCount Q A k
          ((2 * L) / tightScale ((n : ℝ) / g)) X : ℝ≥0∞) ∂wpProbability G g n :=
        actual_separating_lintegral_mono T A MI g k n hg2 _ _ hlength
      _ ≤ ENNReal.ofReal ζ.toReal := hN g hNg n
      _ = ζ := ENNReal.ofReal_toReal hζtop

end WP.V5.GenuineChildCut.TightRates
end

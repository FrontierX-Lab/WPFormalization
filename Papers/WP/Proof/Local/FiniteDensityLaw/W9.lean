import Papers.WP.Proof.Local.OriginalPlanarLimit.Finite
import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalNonleadingIntegral
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Rescale

/-! The physical leading density of revised (W.9) on the original
loop-free planar carrier, with the actual finite leading allocation sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open Set Filter MeasureTheory
open scoped Classical Topology BigOperators

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Local WP.V5.RawFibre WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.Local.BorderedSource
open WP.V5.OriginalLeadingPattern WP.V5.PlanarLimit WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedLeading WP.V5.Stage1.LeadingLimit
open WP.V5.Local.ParabolicMean WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.ExteriorSource WP.V5.RootFunctional WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.LeadingCandidates

private def actualSlotEdges {k : ℕ} (p : SlotPattern k) (hp : p.pairs = ∅) (L : Fin k → ℝ) :
    Fin (Fintype.card p.Edge) → ℝ := fun e => L ((slotEdgeEquiv p hp).symm e)

private def physicalDensityWeight {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (a k : ℕ) (L : Fin k → ℝ) : ℝ :=
  (2 * Real.pi^2)^WP.dimension 0 (a+k) /
    wpVolume G 0 (a+k) (carrierBoundaryLengths a L) * (∏ i, L i) / (k.factorial : ℝ)

/-- The finite leading term of (W.7), restricted to the actual discrete
planar pattern and measured in its independent original physical slots. Its
coefficient multiplies the root integral in the paper's P-normalization. -/
def finiteLeadingPlanarDensity {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (a k : ℕ) (hk : 0 < k) (g n : ℕ) (L : Fin k → ℝ) : ℝ :=
  let p := discretePattern k hk
  physicalDensityWeight G a k L *
    ((leadingKernel (G := G) (skeleton p) {root p} (fun _ => 0) (fun _ => a)
      (actualSlotEdges p rfl L) (g := g) (n := n) / cuspVolume G g n) / physicalArea g n)

/-- The finite density sums over the original leading WP cut classes.
The normalized root volume, physical area, and slot Jacobian agree with
the actual genus/cusp allocation expression. -/
theorem finiteLeadingPlanarDensity_eq_original_classes {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (a k g n : ℕ) (hk : 0 < k)
    (L : Fin k → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let p := discretePattern k hk
    let S := skeleton p
    let x := actualSlotEdges p rfl L
    let U : Finset (Fin (Fintype.card (Vertex p))) := {root p}
    2 * genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)) U (fun _ => 0) +
      (Finset.univ \ U).card + 16 ≤ g →
    finiteLeadingPlanarDensity G a k hk g n L =
      physicalDensityWeight G a k L *
        (((∑ o ∈ leadingClassSet T S U (fun _ => 0) (fun _ => a) (g := g) (n := n),
          (T.cut o.val).volumeProduct G x) / cuspVolume G g n) / physicalArea g n) := by
  dsimp only
  intro hg
  let p := discretePattern k hk
  let x := actualSlotEdges p rfl L
  have hx : ∀ e, 0 ≤ x e := fun e => hL ((slotEdgeEquiv p rfl).symm e)
  have hClass := actual_leading_class_sum_eq_kernel T (g := g) (n := n) (skeleton p)
    {root p} (fun _ => 0) (fun _ => a) (skeleton_connected p) (Finset.singleton_nonempty _)
    hg x hx
  exact congrArg (fun W : ℝ => physicalDensityWeight G a k L *
    (W / cuspVolume G g n / physicalArea g n)) hClass.symm

/-- The printed density, with the original `a!`, `k!`, `P^k`, and exactly one
length factor in every slot. -/
def limitLeadingPlanarDensity (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (a k : ℕ) (lam : ℝ) (L : Fin k → ℝ) : ℝ :=
  (lam / (2 * Real.pi * (2 + lam))) *
    ((WP.XR (WP.densityY lam)) ^ ((a : ℤ)-1) * (2 * Real.pi^2)^(-(k : ℤ)) /
      (a.factorial : ℝ)) *
    (∑ s : Fin k, WP.boundaryFactor (WP.densityY lam) (L s) *
      ∏ i ∈ Finset.univ.erase s,
        (planarCapSeries P G (L i) (WP.XR (WP.densityY lam))).re) *
    (∏ i, L i) / (k.factorial : ℝ)

private theorem original_leadingKernel_uniform {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : SlotPattern k) (a : ℕ) (st : WP.Stable 0 (a+k))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam)) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun m x =>
      (leadingKernel (G := G) (skeleton p) {root p} (fun _ => 0) (fun _ => a)
        x (g := gs m) (n := ns m) / cuspVolume G (gs m) (ns m)) / (ns m : ℝ))
      (fixedModel P G (skeleton p) {root p} (fun _ => 0) (fun _ => a) lam) atTop
      {x | ∀ e, x e ∈ Icc 0 R} := by
  let F (m : ℕ) (x : Fin (Fintype.card p.Edge) → ℝ) :=
    (leadingKernel (G := G) (skeleton p) {root p} (fun _ => 0) (fun _ => a)
      x (g := gs m) (n := ns m) / cuspVolume G (gs m) (ns m)) / (ns m : ℝ)
  let K := fixedModel P G (skeleton p) {root p} (fun _ => 0) (fun _ => a) lam
  have hRoot : ∀ i ∈ ({root p} : Finset _), WP.Stable 0 ((skeleton p).degree i+a) := by
    intro i hi
    have h : i = root p := Finset.mem_singleton.mp hi
    subst i
    simpa only [WP.V5.GlobalAllocation.source_root_degree, Nat.add_comm] using st
  have hCover (e : Fin (Fintype.card p.Edge)) :
      (skeleton p).edgeVertex (e,0) ∈ ({root p} : Finset _) ∨
        (skeleton p).edgeVertex (e,1) ∈ ({root p} : Finset _) := by
    obtain ⟨b,hb⟩ := skeleton_star p e
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  rw [eventually_atTop]
  by_contra h
  push Not at h
  choose t ht x hx herr using h
  have ht' : Tendsto t atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hm.trans (ht m)
  have hMean := actual_leading_kernel_fixed_density P G (skeleton p) (skeleton_connected p) {root p}
    (Or.inl (Finset.card_singleton _)) (fun _ => 0) (fun _ => a) hRoot hCover
    (gs ∘ t) (ns ∘ t) (hg.comp ht') lam hlam (hd.comp ht') R hR x hx
  have hLimit : Tendsto (fun m => F (t m) (x m) - K (x m)) atTop (𝓝 0) := by
    simpa only [F, K, Function.comp_def, Finset.card_singleton, pow_one] using hMean
  obtain ⟨m,hm⟩ := ((Metric.tendsto_nhds.mp hLimit) ε hε).exists
  exact (not_lt_of_ge (herr m)) (by simpa only [Real.dist_eq, abs_sub_comm, sub_zero] using hm)

private theorem positive_weight_bound {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (a k : ℕ) (hk : 0 < k) (st : WP.Stable 0 (a+k)) (R : ℝ) :
    ∀ L : PositiveLengths k, L ∈ physicalBox k R →
      |physicalDensityWeight G a k L.val| ≤
        ((2 * Real.pi^2)^WP.dimension 0 (a+k) / cuspVolume G 0 (a+k)) * R^k / (k.factorial : ℝ) := by
  intro L hL
  have hn : 1 ≤ a+k := by omega
  have hC := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (a+k) st hn
  have hV : cuspVolume G 0 (a+k) ≤ wpVolume G 0 (a+k) (carrierBoundaryLengths a L.val) := by
    have h := (WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_nonempty P G 0 (a+k)
      st hn (carrierBoundaryLengths a L.val) (carrier_lengths_nonnegative a L.val L.property)).1
    simpa only [one_mul] using (le_div_iff₀ hC).mp h
  have hProd : (∏ i, L.val i) ≤ R^k := by
    calc
      _ ≤ ∏ _i : Fin k, R := Finset.prod_le_prod₀ (fun i _ => (L.property i).le) (fun i _ => hL i)
      _ = _ := by simp
  have hVp := hC.trans_le hV
  have hP : 0 ≤ (2 * Real.pi^2 : ℝ)^WP.dimension 0 (a+k) := by positivity
  have hLengths : 0 ≤ ∏ i, L.val i := Finset.prod_nonneg (fun i _ => (L.property i).le)
  have hFact : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  unfold physicalDensityWeight
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (div_nonneg hP hVp.le) hLengths) hFact)]
  apply div_le_div_of_nonneg_right _ hFact
  exact mul_le_mul (div_le_div_of_nonneg_left hP hC hV) hProd hLengths (div_nonneg hP hC.le)

private theorem fixed_model_weight_eq_printed {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (a k : ℕ) (hk : 0 < k) (st : WP.Stable 0 (a+k)) (lam : ℝ) (hlam : 0 < lam)
    (L : PositiveLengths k) :
    let p := discretePattern k hk
    physicalDensityWeight G a k L.val *
      ((lam / (2 * Real.pi * (2 + lam))) * fixedModel P G (skeleton p) {root p}
        (fun _ => 0) (fun _ => a) lam (actualSlotEdges p rfl L.val)) =
      limitLeadingPlanarDensity P G a k lam L.val := by
  let p := discretePattern k hk
  have hp : p.pairs = ∅ := rfl
  have hb : ∀ b ∈ p.blocks, b.card = 1 := by
    intro b h
    obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.card_singleton i
  let y : PositiveLengths (Fintype.card p.Edge) := ⟨actualSlotEdges p hp L.val,
    fun e => L.property ((slotEdgeEquiv p hp).symm e)⟩
  have hSlots : sourceRootLengths p y = L := by
    rw [sourceRootLengths_eq_positiveEquiv p hp]
    apply Subtype.ext
    funext i
    change L.val ((slotEdgeEquiv p hp).symm (slotEdgeEquiv p hp i)) = L.val i
    rw [Equiv.symm_apply_apply]
  let F : FibreFamily G := fun _ _ _ _ _ _ _ _ _ _ _ => 1
  let f : BorelWindowTest 0 1 := ⟨fun _ => 0, measurable_const, ⟨0, le_rfl, by simp⟩⟩
  have hInt : sourceWPIntegral F 0 a k st L.val L.property 0 le_rfl 1 one_pos f =
      wpVolume G 0 (a+k) (carrierBoundaryLengths a L.val) := by
    unfold sourceWPIntegral wpVolume
    simp [F, measureReal_def]
  have hAP := original_planar_signed_density p hb hp F a st y lam hlam 0 le_rfl 1 one_pos f
  have hVol := (actual_root_volume_positive (G := G) 0 a k st hk L.val L.property).ne'
  rw [hSlots, hInt, div_self hVol, one_mul] at hAP
  change physicalDensityWeight G a k L.val *
    ((lam / (2 * Real.pi * (2 + lam))) * fixedModel P G (skeleton p) {root p}
      (fun _ => 0) (fun _ => a) lam y.val) = _
  rw [hAP]
  unfold physicalDensityWeight limitLeadingPlanarDensity
  simp only [WP.dimension, Nat.mul_zero, Nat.zero_add]
  have hP : (2*Real.pi^2 : ℝ)^(a+k-3) ≠ 0 := by positivity
  field_simp [hP, hVol]

/-- Revised (W.9) on the original closed physical box, including face points
with zero lengths. Only the true leading genus/cusp allocations are counted. -/
theorem actual_leading_planar_density_w9 (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (a k : ℕ) (hk : 0 < k) (st : WP.Stable 0 (a+k))
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun m => finiteLeadingPlanarDensity G a k hk (gs m) (ns m))
      (limitLeadingPlanarDensity P G a k lam) atTop {L | ∀ i, L i ∈ Icc 0 R} := by
  let p := discretePattern k hk
  have hp : p.pairs = ∅ := rfl
  let F (m : ℕ) (L : PositiveLengths k) :=
    (leadingKernel (G := G) (skeleton p) {root p} (fun _ => 0) (fun _ => a)
      (actualSlotEdges p hp L.val) (g := gs m) (n := ns m) / cuspVolume G (gs m) (ns m)) / (ns m : ℝ)
  let K (L : PositiveLengths k) :=
    fixedModel P G (skeleton p) {root p} (fun _ => 0) (fun _ => a) lam (actualSlotEdges p hp L.val)
  let Q (L : PositiveLengths k) := L ∈ physicalBox k R
  have hLeading := original_leadingKernel_uniform G p a st gs ns hg lam hlam hd R hR
  have hApprox (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, ∀ L : PositiveLengths k,
      Q L → |F m L - K L| ≤ ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hLeading ε hε)
    refine ⟨N, fun m hm L hL => ?_⟩
    have hBox : ∀ e, actualSlotEdges p hp L.val e ∈ Icc 0 R := fun e =>
      ⟨(L.property ((slotEdgeEquiv p hp).symm e)).le, hL ((slotEdgeEquiv p hp).symm e)⟩
    simpa only [F, K, Real.dist_eq, abs_sub_comm] using (hN m hm _ hBox).le
  obtain ⟨B,hB,hBound⟩ := WP.V5.CompleteMean.bounded_original_fixedModel (G := G)
    p 0 a st gs ns hg lam hlam hd R hR
  have hBK (L : PositiveLengths k) (hL : Q L) : |K L| ≤ B := by
    let y : PositiveLengths (Fintype.card p.Edge) := ⟨actualSlotEdges p hp L.val,
      fun e => L.property ((slotEdgeEquiv p hp).symm e)⟩
    exact hBound y (fun e => hL ((slotEdgeEquiv p hp).symm e))
  have hCoeff := coefficient_tendsto_finite_density gs ns hs lam hlam.le hg hd
  have hRescaled := WP.V5.FiniteMean.uniform_scalar_rescale Q F K hApprox B hB hBK
    (fun m => cuspCoefficient (gs m) (ns m)) (lam / (2*Real.pi*(2+lam))) hCoeff
  let D := ((2 * Real.pi^2)^WP.dimension 0 (a+k) / cuspVolume G 0 (a+k)) * R^k / (k.factorial : ℝ)
  have hD : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hRescaled (ε / (2 * max 1 D)) (div_pos hε (mul_pos two_pos hD))
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  filter_upwards [eventually_ge_atTop N, hn.eventually_ge_atTop 1] with m hm hm₀
  intro L hL
  by_cases hPos : ∀ i, 0 < L i
  · let y : PositiveLengths k := ⟨L,hPos⟩
    have hy : Q y := fun i => (hL i).2
    have hng : (ns m : ℝ) ≠ 0 := by exact_mod_cast (show ns m ≠ 0 by omega)
    have hF : finiteLeadingPlanarDensity G a k hk (gs m) (ns m) L =
        physicalDensityWeight G a k L * (cuspCoefficient (gs m) (ns m) * F m y) := by
      unfold finiteLeadingPlanarDensity
      dsimp only [F, cuspCoefficient, y]
      congr 1
      rw [div_mul_div_comm, mul_comm (ns m : ℝ), mul_div_mul_right _ _ hng]
    have hK := fixed_model_weight_eq_printed G a k hk st lam hlam y
    dsimp only at hK
    rw [hF, ← hK, Real.dist_eq, abs_sub_comm, ← mul_sub, abs_mul]
    calc
      _ ≤ max 1 D * (ε / (2 * max 1 D)) :=
        mul_le_mul ((positive_weight_bound G a k hk st R y hy).trans (le_max_right _ _))
          (hN m hm y hy) (abs_nonneg _) hD.le
      _ < ε := by field_simp; linarith
  · obtain ⟨i,hi⟩ := not_forall.mp hPos
    have hz : L i = 0 := le_antisymm (le_of_not_gt hi) (hL i).1
    have hProd : (∏ j, L j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    simpa only [finiteLeadingPlanarDensity, physicalDensityWeight, limitLeadingPlanarDensity,
      hProd, mul_zero, zero_div, zero_mul, dist_self] using hε

private theorem leading_exterior_kernel_eq {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {k : ℕ} (p : SlotPattern k)
    (g n h a : ℕ) (hr : WP.Stable h (a+k))
    (F : FibreFamily G) (y : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    leadingExteriorKernel p g n h a hr F y R hR j hj f =
      (rootIntegralAt p F h a hr y R hR j hj f /
        wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)) *
      (∏ e, y.val e) *
      (leadingKernel (G := G) (skeleton p) {root p} (fun _ => h) (fun _ => a)
        y.val (g := g) (n := n) / cuspVolume G g n) := by
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  let w := fun gen =>
    if OriginalLeading (skeleton p) {root p} (fun _ => h) gen then (1 : ℝ) else 0
  have hw := original_weighted_allocation_kernel (G := G) p g n h a hr w y
  have hK :
      leadingKernel (G := G) (skeleton p) {root p} (fun _ => h) (fun _ => a)
        y.val (g := g) (n := n) =
        ∑ E : ExteriorAllocation p g n h a,
          if OriginalLeading (skeleton p) {root p} (fun _ => h)
              ((exteriorAllocationEquiv p g n h a hr).symm E).val.1 then
            wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val) *
              exteriorWeight (G := G) p g h a E y
          else 0 := by
    simpa only [w,leadingKernel,Finset.sum_filter,ite_mul,zero_mul,one_mul] using hw
  have hpos := actual_root_volume_positive (G := G) h a k hr (WP.V5.ExteriorSeries.positive_slots p)
    (sourceRootLengths p y).val (sourceRootLengths p y).property
  unfold leadingExteriorKernel
  rw [hK, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E _
  split_ifs
  · field_simp [ne_of_gt hpos]
  · simp only [mul_zero, zero_div]

/-- Exact finite leading term of (W.7) in the physical slots of (W.9).
The measure is the original positive length Lebesgue measure and the
root integral has the printed P-normalization. The original WP and
area denominator and the inverse slot factorial are each used once. -/
theorem leading_planar_w7_contribution_eq_w9_density {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)
    (a k g n : ℕ) (hk : 0 < k) (st : WP.Stable 0 (a+k))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    leadingPatternIntegral F (discretePattern k hk) g n 0 a st R hR j hj f /
      ((k.factorial : ℝ) * physicalArea g n) =
      ∫ L : PositiveLengths k,
        (sourceWPIntegral F 0 a k st L.val L.property R hR j hj f /
          (2*Real.pi^2)^WP.dimension 0 (a+k)) *
          finiteLeadingPlanarDensity G a k hk g n L.val ∂positiveLengthMeasure := by
  let p := discretePattern k hk
  have hp : p.pairs = ∅ := rfl
  let F₀ (L : PositiveLengths k) :=
    (sourceWPIntegral F 0 a k st L.val L.property R hR j hj f /
      (2*Real.pi^2)^WP.dimension 0 (a+k)) *
      finiteLeadingPlanarDensity G a k hk g n L.val
  unfold leadingPatternIntegral
  rw [← integral_div]
  change (∫ y : PositiveLengths (Fintype.card p.Edge),
    leadingExteriorKernel p g n 0 a st F y R hR j hj f /
      ((k.factorial : ℝ) * physicalArea g n) ∂positiveLengthMeasure) =
    ∫ L : PositiveLengths k,F₀ L ∂positiveLengthMeasure
  calc
    _ = ∫ y : PositiveLengths (Fintype.card p.Edge),
        F₀ (sourceRootLengths p y) ∂positiveLengthMeasure := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [leading_exterior_kernel_eq p g n 0 a st F y R hR j hj f, source_jacobian_slots p hp]
        have he : actualSlotEdges p hp (sourceRootLengths p y).val = y.val := by
          rw [sourceRootLengths_eq_positiveEquiv p hp]
          funext i
          change y.val (slotEdgeEquiv p hp ((slotEdgeEquiv p hp).symm i)) = y.val i
          rw [Equiv.apply_symm_apply]
        have hRoot : rootIntegralAt p F 0 a st y R hR j hj f =
            sourceWPIntegral F 0 a k st (sourceRootLengths p y).val
              (sourceRootLengths p y).property R hR j hj f := rfl
        unfold F₀ finiteLeadingPlanarDensity physicalDensityWeight
        rw [hRoot]
        change _ = (_ / (2*Real.pi^2)^WP.dimension 0 (a+k)) *
          (physicalDensityWeight G a k (sourceRootLengths p y).val *
            ((leadingKernel (G := G) (skeleton p) {root p} (fun _ => 0) (fun _ => a)
              (actualSlotEdges p hp (sourceRootLengths p y).val) (g:=g) (n:=n) /
              cuspVolume G g n) / physicalArea g n))
        rw [he]
        unfold physicalDensityWeight
        have hP : (2*Real.pi^2 : ℝ)^WP.dimension 0 (a+k) ≠ 0 := by positivity
        simp only [div_eq_mul_inv,mul_inv_rev]
        calc
          _ = _ * (((2*Real.pi^2 : ℝ)^WP.dimension 0 (a+k))⁻¹ *
              (2*Real.pi^2)^WP.dimension 0 (a+k)) := by
            rw [inv_mul_cancel₀ hP,mul_one]
          _ = _ := by ring
    _ = _ := by
      rw [sourceRootLengths_eq_positiveEquiv p hp]
      exact (positiveLengthEquiv_measurePreserving (slotEdgeEquiv p hp)).integral_comp
        (positiveLengthEquiv (slotEdgeEquiv p hp)).measurableEmbedding F₀

/-- The original finite leading integral vanishes outside its printed
genus-zero discrete slot pattern. At positive parent genus the exact
leading allocation family is determined by the exterior root candidate. -/
theorem leading_w7_pattern_eq_zero_of_nonplanar_shape {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G) {k : ℕ} (p : SlotPattern k)
    (g n h a : ℕ) (hg : 1 ≤ g) (st : WP.Stable h (a+k))
    (hn : ¬ (h = 0 ∧ p.pairs = ∅ ∧ ∀ b ∈ p.blocks, b.card = 1))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    leadingPatternIntegral F p g n h a st R hR j hj f = 0 := by
  have hNo : leadingCandidates (skeleton p) {root p} (fun _ => h) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun b hb => hn (candidate_original_shape p h b hb)
  have hCover (e : Fin (Fintype.card p.Edge)) :
      (skeleton p).edgeVertex (e,0) ∈ ({root p} : Finset _) ∨
        (skeleton p).edgeVertex (e,1) ∈ ({root p} : Finset _) := by
    obtain ⟨side, hs⟩ := skeleton_star p e
    fin_cases side
    · exact Or.inl (Finset.mem_singleton.mpr hs)
    · exact Or.inr (Finset.mem_singleton.mpr hs)
  have hK (y : PositiveLengths (Fintype.card p.Edge)) :
      leadingKernel (G := G) (skeleton p) {root p} (fun _ => h) (fun _ => a)
        y.val (g := g) (n := n) = 0 := by
    unfold leadingKernel
    rw [leading_genus_family_eq_image (skeleton p) (skeleton_connected p) {root p}
      (Finset.singleton_nonempty _) (fun _ => h) hCover g hg, hNo, Finset.image_empty, Finset.sum_empty]
  have hZero (y : PositiveLengths (Fintype.card p.Edge)) :
      leadingExteriorKernel p g n h a st F y R hR j hj f = 0 := by
    rw [leading_exterior_kernel_eq, hK, zero_div, mul_zero]
  unfold leadingPatternIntegral
  simp only [hZero,integral_zero]

end WP.V5.Local.FiniteDensityLaw

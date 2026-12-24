import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenAnchorTransverse
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitPositive

/-! A compact anchor fits in one genuine finite Green superlevel, and a
nearby transverse regular level has perimeter bounded independently of
the original comparison domain. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- A fixed positive level interval contains a transverse regular anchor
for every smooth original test domain. All the chosen perimeters share
one finite uniform bound, sufficient for the paper's existential threshold. -/
theorem actual_green_transverse_anchors_bounded_perimeter
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsConnected U)
    (hCompact : IsCompact (closure U)) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (D : Set (OrbitSurface Γ)),
      HasNativeSmoothBoundary Γ D →
      ∃ t ∈ Ioo a b,
        let K := positiveGreenSuperlevel U o u t
        IsOpen K ∧ IsConnected K ∧ IsCompact (closure K) ∧ o ∈ K ∧
          HasNativeSmoothBoundary Γ K ∧ NativeBoundariesTransverse Γ D K ∧
          (Measure.hausdorffMeasure 1 (frontier K)).toReal ≤ M := by
  let P (t : ℝ) := (Measure.hausdorffMeasure 1
    (frontier (positiveGreenSuperlevel U o u t))).toReal
  let E (n : ℕ) := {t ∈ Ioo a b | P t ≤ (n : ℝ)}
  have hUnion : ⋃ n, E n = Ioo a b := by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.mp ht
      exact hn.1
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_ge (P t)
      exact mem_iUnion.mpr ⟨n,ht,hn⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, volume (E n) ≠ 0 := by
    by_contra! h
    have he : volume (Ioo a b) = 0 := hUnion ▸ measure_iUnion_null h
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at he
    exact (sub_pos.mpr hab).not_ge he
  refine ⟨n, Nat.cast_nonneg n, fun D hDS => ?_⟩
  have hAE := actual_green_ae_transverse_to_smooth_domain Γ D hDS U hU o ho
    u hCont hBoundary hPole hHarmonic
  have hChoice : ∃ t ∈ E n, GreenRegularLevel Γ U o u t ∧
      NativeBoundariesTransverse Γ D (positiveGreenSuperlevel U o u t) := by
    by_contra! h
    apply hn
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hAE.mono fun t ht he => h t he (ht (ha.trans he.1.1)).1 (ht (ha.trans he.1.1)).2
  obtain ⟨t,ht,htR,htCross⟩ := hChoice
  have htp : 0 < t := ha.trans ht.1.1
  have hK := positive_green_superlevel_open_and_closure U hU o ho u hCont hBoundary hPole t htp
  have hKC : IsCompact (closure (positiveGreenSuperlevel U o u t)) :=
    hCompact.of_isClosed_subset isClosed_closure (hK.2.trans subset_closure)
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn.isPreconnected
  exact ⟨t,ht.1,hK.1,
    actual_green_positive_superlevel_connected Γ U hU hCompact o ho u hCont hBoundary hPole hHarmonic t htp,
    hKC,⟨ho,Or.inl rfl⟩,
    actual_green_regular_superlevel_has_smooth_boundary Γ U hU o ho u hCont hBoundary hPole hHarmonic t htp htR,
    htCross,ht.2⟩

/-- The same increasing family of actual Dirichlet Green functions supplies
a finite positive superlevel containing any prescribed compact anchor. -/
theorem actual_green_exhaustion_contains_compact_anchor
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ) (ho : ∀ n, o ∈ U n)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hPole : ∀ n, Tendsto (u n) (𝓝[≠] o) atTop)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (K : Set (OrbitSurface Γ)) (hCompact : IsCompact K) :
    ∃ n : ℕ, ∃ b > (0 : ℝ), K ⊆ positiveGreenSuperlevel (U n) o (u n) b := by
  have hNear := (hPole 0).eventually_gt_atTop (1 : ℝ)
  rw [eventually_nhdsWithin_iff] at hNear
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hNear
  obtain ⟨q,hq,hqo⟩ := exists_punctured_quotient_ball Γ o r hr
  have hq₁ : 1 < u 0 q := hR hq hqo
  let t (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  let Kₙ (n : ℕ) := positiveGreenSuperlevel (U n) o (u n) (t n)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hKₙopen (n : ℕ) : IsOpen (Kₙ n) :=
    (positive_green_superlevel_open_and_closure (U n) (hU n) o (ho n) (u n)
      (hCont n) (hBoundary n) (hPole n) (t n) (ht n)).1
  have htAnti : Antitone t := by
    intro n m hnm
    dsimp [t]
    apply one_div_le_one_div_of_le (by positivity)
    have hle : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    linarith only [hle]
  have hKₙMono : Monotone Kₙ := by
    intro n m hnm p hp
    refine ⟨hUMono hnm hp.1, hp.2.imp_right fun hp' => ?_⟩
    exact (htAnti hnm).trans_lt (hp'.trans_le (hMono p hnm))
  have hAll : (univ : Set (OrbitSurface Γ)) ⊆ ⋃ n, Kₙ n := by
    intro p _
    by_cases hpo : p = o
    · exact mem_iUnion.mpr ⟨0,hpo.symm ▸ ho 0,Or.inl hpo⟩
    obtain ⟨c,hc,hH⟩ := actual_green_exhaustion_harnack Γ o U hU hUMono hCover u
      hHarmonic hPos q hqo p hpo
    have hpU : ∀ᶠ n in atTop, p ∈ U n := by
      have hp : p ∈ ⋃ n, U n := hCover.symm ▸ mem_univ p
      obtain ⟨n,hn⟩ := mem_iUnion.mp hp
      exact (eventually_ge_atTop n).mono fun m hm => hUMono hm hn
    have hTc : ∀ᶠ n in atTop, t n < c := by
      obtain ⟨n,hn⟩ := exists_nat_gt c⁻¹
      filter_upwards [eventually_ge_atTop n] with m hm
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)+1)).mpr
      have hj : c⁻¹ < (m : ℝ)+1 := hn.trans_le
        ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one))
      have hh := (div_lt_iff₀ hc).mp (show (1 : ℝ)/c < (m : ℝ)+1 by simpa only [one_div] using hj)
      simpa [mul_comm] using hh
    have hEventually : ∀ᶠ n in atTop, p ∈ Kₙ n := by
      filter_upwards [hH,hpU,hTc] with n hn hpn htn
      have hu : 1 < u n q := hq₁.trans_le (hMono q (Nat.zero_le n))
      have hcc : c ≤ c*u n q := by
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left hu.le hc.le)
      exact ⟨hpn,Or.inr (htn.trans_le (hcc.trans hn))⟩
    obtain ⟨n,hn⟩ := hEventually.exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨n,hn⟩ := hCompact.elim_directed_cover Kₙ hKₙopen
    ((subset_univ K).trans hAll) hKₙMono.directed_le
  exact ⟨n,t n,ht n,hn⟩

/-- In the (X.6) comparison, each smooth test domain can be enlarged by
a true transverse compact anchor. The anchor contains the same prescribed
compact set of based generators and the perimeter charge is uniform in the
test domain. The enlargement has the original one-sided and length data. -/
theorem actual_green_exhaustion_transverse_anchored_union
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : OrbitSurface Γ) (U : ℕ → Set (OrbitSurface Γ)) (hU : ∀ n, IsOpen (U n))
    (hConn : ∀ n, IsConnected (U n)) (hUC : ∀ n, IsCompact (closure (U n)))
    (hUMono : Monotone U) (hCover : ⋃ n, U n = univ) (ho : ∀ n, o ∈ U n)
    (u : ℕ → OrbitSurface Γ → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {o}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hPole : ∀ n, Tendsto (u n) (𝓝[≠] o) atTop)
    (hHarmonic : ∀ n (z : ℍ), OrbitSurface.projection Γ z ∈ U n \ {o} →
      HarmonicAt (realComplexLift Γ (u n)) (z : ℂ))
    (hPos : ∀ n q, q ∈ U n \ {o} → 0 ≤ u n q)
    (T : Set (OrbitSurface Γ)) (hT : IsCompact T) :
    let P (D : Set (OrbitSurface Γ)) := (Measure.hausdorffMeasure 1 (frontier D)).toReal
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (D : Set (OrbitSurface Γ)), IsOpen D → IsConnected D →
      IsCompact (closure D) → o ∈ D → HasNativeSmoothBoundary Γ D →
      ∃ K : Set (OrbitSurface Γ), T ⊆ K ∧ o ∈ K ∧ IsOpen K ∧ IsConnected K ∧
        IsCompact (closure K) ∧ HasNativeSmoothBoundary Γ K ∧ NativeBoundariesTransverse Γ D K ∧
        IsConnected (D ∪ K) ∧ P (D ∪ K) ≤ P D + M ∧
        (∀ q ∈ frontier (D ∪ K), ∀ V₀ ∈ 𝓝 q,
          ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected ((D ∪ K) ∩ V)) ∧
        (∀ A : Set ℍ, IsCompact A →
          Measure.hausdorffMeasure 1 (frontier (OrbitSurface.projection Γ ⁻¹' (D ∪ K)) ∩ A) < ⊤) := by
  dsimp only
  obtain ⟨n,b,hb,hTn⟩ := actual_green_exhaustion_contains_compact_anchor Γ o U hU hUMono
    hCover ho u hMono hCont hBoundary hPole hHarmonic hPos T hT
  obtain ⟨M,hM,hChoice⟩ := actual_green_transverse_anchors_bounded_perimeter Γ (U n)
    (hU n) (hConn n) (hUC n) o (ho n) (u n) (hCont n) (hBoundary n) (hPole n)
    (hHarmonic n) (b/2) b (half_pos hb) (half_lt_self hb)
  refine ⟨M,hM,fun D hD hDC hDCompact hoD hDS => ?_⟩
  obtain ⟨t,ht,hK,hKC,hKCompact,hoK,hKS,hCross,hPerim⟩ := hChoice D hDS
  let K := positiveGreenSuperlevel (U n) o (u n) t
  have hTK : T ⊆ K := fun q hq => ⟨(hTn hq).1,
    (hTn hq).2.imp_right (fun h => ht.2.trans h)⟩
  have hCon : IsConnected (D ∪ K) :=
    ⟨⟨o,Or.inl hoD⟩,IsPreconnected.union' ⟨o,hoD,hoK⟩ hDC.isPreconnected hKC.isPreconnected⟩
  have hP := (actual_precompact_smooth_domain_union_perimeter_le Γ D K hDCompact hKCompact hDS hKS).2
  exact ⟨K,hTK,hoK,hK,hKC,hKCompact,hKS,hCross,hCon,
    hP.trans (add_le_add_right hPerim _),
    actual_transverse_domain_union_preconnected_boundary_slices Γ D K hD hK hDS hKS hCross,
    actual_smooth_domain_union_upstairs_frontier_locally_finite Γ D K hDS hKS⟩

end WP.V5.Local.ConformalWitness.AnchoredHull

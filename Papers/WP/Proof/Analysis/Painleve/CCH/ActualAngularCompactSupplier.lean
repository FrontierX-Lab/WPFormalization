import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactSupplierOn

/-! Angular bounds raise the threshold of the same actual compact primitive and selector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveAngularReturn
open Complex Set Filter Metric MeasureTheory
open PainleveMiddleClockPhase PainleveRealClockPhase PainleveGlobalSlowFlow PainleveClockDomain
open PainleveGlobalPeriods PainleveGlobalUnivalence PainleveUnboundedSchwarz PainleveSchwarzMiddle
open PainleveOriginalSchwarz PainleveCardano PainleveNote9FullDomain PainleveNativeElliptic
open PainleveOriginalBulkQ PainleveBulkSchwarzPhase PainleveBulkAdiabatic PainleveFiniteBulk
open PainleveCompactReturn PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix
open PainleveCriticalSegment PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open PainleveBorel
open scoped _root_.Topology

def CompactAbsoluteReady (K : Set ℂ) (T R : ℝ) (x : ℂ) : Prop :=
  upperEnergy x ∈ K ∧ T ≤ ‖x‖ ∧ x.im < -(R + 1) ∧ OrdinaryUpperEntrance x

def angularThreshold (T R θ : ℝ) : ℝ := max T ((2 * R + 2) / θ)

lemma angular_implies_absolute {T R θ : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    {x : ℂ} (hx : angularThreshold T R θ ≤ ‖x‖) (hIm : x.im ≤ -θ * ‖x‖) :
    T ≤ ‖x‖ ∧ x.im < -(R + 1) ∧ 2 * R + 2 ≤ θ * ‖x‖ := by
  have hT := (le_max_left T ((2 * R + 2) / θ)).trans hx
  have hQ := (div_le_iff₀ hθ).mp ((le_max_right T ((2 * R + 2) / θ)).trans hx)
  exact ⟨hT, by nlinarith, by nlinarith⟩

lemma angular_cycle_physical_guard {a M R θ : ℝ} (hM : 0 < M) (hR : R = 8 * M)
    (hθ : 0 < θ) (hθone : θ < 1) {s x : ℂ} {f : Fin 7 → PrefixSpace}
    (hf : IsActualCompactCycle a M s x f) (hx : 2 * R + 2 ≤ θ * ‖x‖)
    (hIm : x.im ≤ -θ * ‖x‖) (i : Fin 7) (t : ℝ) :
    ‖x‖ / 2 ≤ ‖prefixCurveX x (f i) t‖ ∧
      (prefixCurveX x (f i) t).im ≤ -θ * ‖x‖ / 2 := by
  have hD := actual_compact_cycle_displacement hf i t
  have hDM : 7 * M ≤ θ * ‖x‖ / 2 := by rw [hR] at hx; nlinarith
  have hθN : θ * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hθone.le
  have hNorm := norm_le_norm_add_norm_sub (prefixCurveX x (f i) t) x
  have hY := (abs_le.mp ((abs_im_le_norm (prefixCurveX x (f i) t - x)).trans hD)).2
  simp only [sub_im] at hY
  exact ⟨by linarith, by linarith⟩

/-- One selector is chosen before theta. All angles use that same actual seven-piece witness. -/
theorem exists_actual_angular_compact_next (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ (a M R T C V : ℝ) (next : ℂ → ℂ),
    0 < a ∧ 0 < M ∧ R = 8 * M ∧ 1 ≤ T ∧ 0 < C ∧ 0 < V ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → ∀ x : ℂ, upperEnergy x ∈ K →
      angularThreshold T R θ ≤ ‖x‖ → x.im ≤ -θ * ‖x‖ → OrdinaryUpperEntrance x →
      ∃ f : Fin 7 → PrefixSpace, IsActualCompactCycle a M (upperEnergy x) x f ∧
        next x = prefixCurveX x (f 6) 1 ∧ ActualCompactStep C x (next x) ∧
        (∀ i t, t ∈ Icc (0 : ℝ) 1 →
          (actualNativeSolution .upper (prefixCurveX x (f i) t) = -4 ↔
            (i = 0 ∧ t = 0) ∨ (i = 6 ∧ t = 1))) ∧
        (∀ (i : Fin 7) (t : ℝ), ‖x‖ / 2 ≤ ‖prefixCurveX x (f i) t‖ ∧
          (prefixCurveX x (f i) t).im ≤ -θ * ‖x‖ / 2) ∧
        ‖next x - x‖ ≤ V ∧ ‖upperEnergy (next x) - upperEnergy x‖ ≤ V / ‖x‖) ∧
    (∀ x : ℂ, ¬CompactAbsoluteReady K T R x → next x = x) := by
  classical
  obtain ⟨a, M, R, T, C, V, ha, hM, hR, hT, hC, hV, hs⟩ :=
    exists_actual_compact_supplier_on K hK hsub
  let F (x : ℂ) (hx : CompactAbsoluteReady K T R x) : Fin 7 → PrefixSpace :=
    Classical.choose (hs x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)
  let next (x : ℂ) : ℂ := if hx : CompactAbsoluteReady K T R x then
    prefixCurveX x (F x hx 6) 1 else x
  refine ⟨a, M, R, T, C, V, next, ha, hM, hR, hT, hC, hV, ?_, ?_⟩
  · intro θ hθ hθone x hx hNorm hIm hOrd
    have hgeo := angular_implies_absolute hθ (by rw [hR]; positivity) hNorm hIm
    have hReady : CompactAbsoluteReady K T R x := ⟨hx, hgeo.1, hgeo.2.1, hOrd⟩
    have hf := Classical.choose_spec (hs x hx hgeo.1 hgeo.2.1 hOrd)
    have he : next x = prefixCurveX x (F x hReady 6) 1 := by
      simp only [next, dite_eq_left hReady]
    change IsActualCompactCycle a M (upperEnergy x) x (F x hReady) ∧ _ at hf
    refine ⟨F x hReady, hf.1, he, ?_, hf.2.2.1, ?_, ?_, ?_⟩
    · rw [he]
      exact hf.2.1
    · exact angular_cycle_physical_guard hM hR hθ hθone hf.1 hgeo.2.2 hIm
    · rw [he]
      exact hf.2.2.2.1
    · rw [he]
      exact hf.2.2.2.2
  · intro x hx
    simp only [next, dite_eq_right hx]

/-- Any old actual selector stays literally unchanged when its inputs satisfy a smaller angle. -/
lemma old_compact_next_angular_compatibility {ζ T R C V θ : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (next : ℂ → ℂ)
    (hnext : ∀ x, CompactAdmissible ζ T R x → ActualCompactStep C x (next x) ∧
      ‖next x - x‖ ≤ V ∧ ‖upperEnergy (next x) - upperEnergy x‖ ≤ V / ‖x‖)
    {x : ℂ} (hs : upperEnergy x ∈ bulkOuter ζ) (hx : angularThreshold T R θ ≤ ‖x‖)
    (hIm : x.im ≤ -θ * ‖x‖) (hOrd : OrdinaryUpperEntrance x) :
    ActualCompactStep C x (next x) ∧ ‖next x - x‖ ≤ V ∧
      ‖upperEnergy (next x) - upperEnergy x‖ ≤ V / ‖x‖ := by
  have hg := angular_implies_absolute hθ hR hx hIm
  exact hnext x ⟨hs, hg.1, hg.2.1, hOrd⟩

/-- Literal theta=1/32 compatibility for the existing next object, without redefining it. -/
lemma old_compact_next_thirtysecond {ζ T R C V : ℝ} (hR : 0 < R) (next : ℂ → ℂ)
    (hnext : ∀ x, CompactAdmissible ζ T R x → ActualCompactStep C x (next x) ∧
      ‖next x - x‖ ≤ V ∧ ‖upperEnergy (next x) - upperEnergy x‖ ≤ V / ‖x‖)
    {x : ℂ} (hs : upperEnergy x ∈ bulkOuter ζ) (hx : max T (64 * (R + 1)) ≤ ‖x‖)
    (hIm : x.im ≤ -‖x‖ / 32) (hOrd : OrdinaryUpperEntrance x) :
    ActualCompactStep C x (next x) ∧ ‖next x - x‖ ≤ V ∧
      ‖upperEnergy (next x) - upperEnergy x‖ ≤ V / ‖x‖ := by
  apply old_compact_next_angular_compatibility (θ := 1 / 32) (by norm_num) hR next hnext hs
  · convert hx using 1
    unfold angularThreshold
    congr 1
    ring
  · linarith
  · exact hOrd

end WP.Analysis.PainleveAngularReturn

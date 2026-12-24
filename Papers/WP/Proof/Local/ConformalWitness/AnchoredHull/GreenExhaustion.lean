import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLevel
import Papers.WP.Proof.Local.AreaRootedClasses.RootClassBorel

/-! The same-surface infinite-area contradiction for increasing physical
Dirichlet Green functions. It uses the Harnack comparison and the actual
superlevel area estimate, with the pole discarded as a physical null set. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.AreaRootedClasses
open WP.V5.Local.Statements

/-- A point on the original quotient has zero physical area, including
on every infinite-area surface. -/
theorem actual_quotient_area_singleton (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (p : OrbitSurface Γ) : area Γ {p} = 0 := by
  let : T2Space (OrbitSurface Γ) := quotient_t2_of_geometry Γ (C.geometry Γ)
  obtain ⟨z, rfl⟩ := projection_surjective Γ p
  rw [area, Measure.map_apply (measurable_projection Γ) (measurableSet_singleton _)]
  have h : (projection Γ ⁻¹' {projection Γ z}) ⊆ range (fun a : Deck Γ => a • z) := by
    intro w hw
    change projection Γ w = projection Γ z at hw
    exact (projection_eq_iff Γ z w).mp hw.symm
  have hz (p : ℍ) : (volume : Measure ℍ) {p} = 0 := by
    rw [UpperHalfPlane.volume_eq_lintegral, image_singleton]
    simp
  let : NullSingletonClass (volume : Measure ℍ) := ⟨hz⟩
  have hCount := countable_range (fun a : Deck Γ => a • z)
  apply measure_mono_null h
  rw [Measure.restrict_apply hCount.measurableSet]
  exact measure_mono_null inter_subset_left (hCount.measure_zero _)

/-- Uniform area of a fixed positive superlevel and the Harnack comparison
rule out divergence off the pole in an infinite-area exhaustion. -/
theorem exhaustion_bounded_of_uniform_level {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (hArea : μ univ = ⊤)
    (o : X) (hNull : μ {o} = 0) (u : ℕ → X → ℝ)
    (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarnack : ∀ p ≠ o, ∀ q ≠ o, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, c * u n p ≤ u n q)
    (M : ℝ) (hLevel : ∀ n, μ {q | q ≠ o ∧ 1 < u n q} ≤ ENNReal.ofReal M) :
    ∀ p ≠ o, ∃ B : ℝ, ∀ n, u n p ≤ B := by
  intro p hp
  by_contra! h
  have hpInf : Tendsto (fun n => u n p) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨n, hn⟩ := h b
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hn.le.trans (hMono p hm)
  let V (n : ℕ) := {q | q ≠ o ∧ 1 < u n q}
  have hV : Monotone V := by
    intro m n hmn q hq
    exact ⟨hq.1, hq.2.trans_le (hMono q hmn)⟩
  have hUnion : ⋃ n, V n = ({o} : Set (X))ᶜ := by
    ext q
    simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.1
    · intro hq
      obtain ⟨c, hc, hComp⟩ := hHarnack p hp q hq
      have hInf := hpInf.const_mul_atTop hc
      have hF : ∀ᶠ n in atTop, 1 < u n q := by
        filter_upwards [hInf.eventually_gt_atTop 1, hComp] with n hn hc'
        exact hn.trans_le hc'
      obtain ⟨n, hn⟩ := hF.exists
      exact ⟨n, hq, hn⟩
  have hFull : μ ({o} : Set (X))ᶜ = ⊤ := by
    rw [measure_compl (measurableSet_singleton o) (by rw [hNull]; exact ENNReal.zero_ne_top),
      hArea, hNull, tsub_zero]
  have hB : μ (⋃ n, V n) ≤ ENNReal.ofReal M := by
    rw [hV.measure_iUnion]
    exact iSup_le hLevel
  rw [hUnion, hFull] at hB
  exact (not_le_of_gt ENNReal.ofReal_lt_top) hB

/-- Uniform physical Green superlevel areas and the positive Harnack
comparison on the same exhaustion rule out divergence away from the pole. -/
theorem actual_green_exhaustion_bounded (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (hArea : area Γ univ = ⊤)
    (o : OrbitSurface Γ) (u : ℕ → OrbitSurface Γ → ℝ)
    (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarnack : ∀ p ≠ o, ∀ q ≠ o, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, c * u n p ≤ u n q)
    (M : ℝ) (hLevel : ∀ n, area Γ {q | q ≠ o ∧ 1 < u n q} ≤ ENNReal.ofReal M) :
    ∀ p ≠ o, ∃ B : ℝ, ∀ n, u n p ≤ B := by
  let : T2Space (OrbitSurface Γ) := quotient_t2_of_geometry Γ (C.geometry Γ)
  exact exhaustion_bounded_of_uniform_level (area Γ) hArea o
    (actual_quotient_area_singleton C Γ o) u hMono hHarnack M hLevel

/-- The exact numerical Green-level bound implies the physical exhaustion
finiteness as soon as the original flux/coarea quantities are supplied. -/
theorem actual_green_exhaustion_bounded_of_levels (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (hArea : area Γ univ = ⊤)
    (o : OrbitSurface Γ) (u : ℕ → OrbitSurface Γ → ℝ)
    (hMono : ∀ q, Monotone (fun n => u n q))
    (hHarnack : ∀ p ≠ o, ∀ q ≠ o, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, c * u n p ≤ u n q)
    (v : ℕ → ℝ → ℝ)
    (hLevel : ∀ n t, 0 < t →
      area Γ {q | q ≠ o ∧ t < u n q} = ENNReal.ofReal (v n t))
    (V κ : ℝ) (hV : 0 < V) (hκ : 0 < κ)
    (hv : ∀ n, AntitoneOn (v n) (Ici 0))
    (hDiff : ∀ n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      V ≤ v n t → ∃ d : ℝ, HasDerivAt (v n) d t ∧ κ ^ 2 * (v n t) ^ 2 ≤ -d) :
    ∀ p ≠ o, ∃ B : ℝ, ∀ n, u n p ≤ B := by
  apply actual_green_exhaustion_bounded C Γ hArea o u hMono hHarnack
    (max V (κ ^ 2 * (1 : ℝ))⁻¹)
  intro n
  rw [hLevel n 1 zero_lt_one]
  exact ENNReal.ofReal_le_ofReal (anchored_green_level_bound (v n) V κ hV hκ
    (hv n) (hDiff n) 1 zero_lt_one)

end WP.V5.Local.ConformalWitness.AnchoredHull

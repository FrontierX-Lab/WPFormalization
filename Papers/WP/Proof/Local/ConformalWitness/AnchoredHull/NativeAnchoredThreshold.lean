import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.Threshold
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularPerimeter
import Papers.WP.Proof.Geometry.HyperbolicMeasure

/-! The native anchored threshold follows from the exact original area
and perimeter of the two sets used in (X.5), with the paper's rounding slack. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel

/-- The exact physical large-area inference (X.6). The outward approximants
and their selected outer caps use the same native area and boundary measure. -/
theorem actual_native_anchored_perimeter_lower_of_approximating_caps
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (Caps : Set (Set (OrbitSurface Γ))) (Y₀ D K : Set (OrbitSurface Γ))
    (h : ℝ) (hh : 0 < h) :
    let A := OrbitSurface.area Γ
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let p (E : Set (OrbitSurface Γ)) := (H (frontier E)).toReal
    let M := sSup (A '' {C ∈ Caps | Y₀ ⊆ C})
    M < ⊤ →
    (∀ ε > 0, ∃ Ω C : Set (OrbitSurface Γ),
      D ∪ K ⊆ Ω ∧ IsCompact (closure Ω) ∧ Y₀ ⊆ C ∧
      p Ω ≤ p D + p K + ε ∧ p C ≤ p Ω ∧ (A Ω).toReal - p Ω ≤ (A C).toReal ∧
      (p C ≤ h * (A C).toReal → C ∈ Caps)) →
    anchoredAreaThreshold h (p K) M.toReal ≤ (A D).toReal →
    anchoredIsoperimetricCoefficient h * (A D).toReal ≤ p D := by
  intro A H p M hM hApprox hLarge
  apply anchored_perimeter_lower_of_approximating_caps h (p K) (A D).toReal (p D)
    M.toReal hh _ hLarge
  intro ε hε
  obtain ⟨Ω,C,hΩ,hK,hAnchor,hPerimeter,hC₁,hC₂,hBad⟩ := hApprox ε hε
  have hAreaFinite : A Ω ≠ ⊤ := ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hArea : (A D).toReal ≤ (A Ω).toReal :=
    ENNReal.toReal_mono hAreaFinite (measure_mono (subset_union_left.trans hΩ))
  refine ⟨(A C).toReal, p C, hC₁.trans hPerimeter, by linarith only [hArea,hPerimeter,hC₂], ?_⟩
  intro hBadC
  have hA : A C ≤ M := le_sSup ⟨C,⟨hBad hBadC,hAnchor⟩,rfl⟩
  exact ENNReal.toReal_mono hM.ne hA

/-- The literal unrounded union is already sufficient for (X.6) whenever
its selected original hull satisfies the two cap bounds. -/
theorem actual_native_anchored_perimeter_lower_of_union_cap
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (Caps : Set (Set (OrbitSurface Γ))) (Y₀ D K C : Set (OrbitSurface Γ))
    (h : ℝ) (hh : 0 < h)
    (hD : IsCompact (closure D)) (hK : IsCompact (closure K))
    (hDS : HasNativeSmoothBoundary Γ D) (hKS : HasNativeSmoothBoundary Γ K) :
    let A := OrbitSurface.area Γ
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let p (E : Set (OrbitSurface Γ)) := (H (frontier E)).toReal
    let M := sSup (A '' {E ∈ Caps | Y₀ ⊆ E})
    M < ⊤ → Y₀ ⊆ C →
    p C ≤ p (D ∪ K) → (A (D ∪ K)).toReal - p (D ∪ K) ≤ (A C).toReal →
    (p C ≤ h * (A C).toReal → C ∈ Caps) →
    anchoredAreaThreshold h (p K) M.toReal ≤ (A D).toReal →
    anchoredIsoperimetricCoefficient h * (A D).toReal ≤ p D := by
  intro A H p M hM hYC hP hC hBad hLarge
  apply actual_native_anchored_perimeter_lower_of_approximating_caps Γ Caps Y₀ D K h hh
    hM _ hLarge
  intro ε hε
  have hScope : IsCompact (closure (D ∪ K)) := by
    rw [closure_union]
    exact hD.union hK
  have hU := (actual_precompact_smooth_domain_union_perimeter_le Γ D K hD hK hDS hKS).2
  exact ⟨D ∪ K,C,Subset.rfl,hScope,hYC,by linarith only [hU,hε],hP,hC,hBad⟩

end WP.V5.Local.ConformalWitness.AnchoredHull

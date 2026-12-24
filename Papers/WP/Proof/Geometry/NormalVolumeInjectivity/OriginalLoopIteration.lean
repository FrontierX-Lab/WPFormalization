import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalExponentialMultiplicity

/-! Iterating the original based loop via genuine bounded exponential lifts. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Actual original exponential lift of a parametrized path, with both
actual original velocity endpoints fixed. -/
def OriginalLiftedPath {p : M} (R : ℝ) (γ : ℝ → M) (a b : ℂ) : Prop :=
  ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ β 0 = a ∧ β 1 = b ∧
    EqOn (exponential w p ∘ β) γ (Icc 0 1) ∧ MapsTo β (Icc 0 1) (tangentBall w p R)

/-- Lifts that end at a common original velocity have a common initial
velocity. This uses the local original exponential on the entire lift. -/
theorem original_liftedPath_eq_starts_of_common_end
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R : ℝ}
    (hK : 0 < K) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) {p : M}
    {γ : ℝ → M} {a b c : ℂ}
    (h₁ : OriginalLiftedPath w (p := p) R γ a c) (h₂ : OriginalLiftedPath w (p := p) R γ b c) :
    a = b := by
  obtain ⟨β₁, hβ₁, h0₁, h1₁, hEq₁, hD₁⟩ := h₁
  obtain ⟨β₂, hβ₂, h0₂, h1₂, hEq₂, hD₂⟩ := h₂
  let J := Icc (0 : ℝ) 1
  let D : Set ℂ := tangentBall w p R
  let P (v : D) := exponential w p v
  let β₁' (t : J) : D := ⟨β₁ t, hD₁ t.2⟩
  let β₂' (t : J) : D := ⟨β₂ t, hD₂ t.2⟩
  let o : J := ⟨0, le_rfl, zero_le_one⟩
  let u : J := ⟨1, zero_le_one, le_rfl⟩
  let _ : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hP : IsLocalHomeomorph P :=
    original_exponential_on_tangentBall_isLocalHomeomorph w hw hComplete hK hShort hCurv p
  have hB₁ : Continuous β₁' :=
    ((continuousOn_iff_continuous_domRestrict.mp hβ₁)).subtype_mk (fun t ↦ hD₁ t.2)
  have hB₂ : Continuous β₂' :=
    ((continuousOn_iff_continuous_domRestrict.mp hβ₂)).subtype_mk (fun t ↦ hD₂ t.2)
  have hEq : P ∘ β₁' = P ∘ β₂' := funext fun t ↦
    (hEq₁ t.2).trans (hEq₂ t.2).symm
  have hEnd : β₁' u = β₂' u := Subtype.ext (h1₁.trans h1₂.symm)
  have hSame := (T2Space.isSeparatedMap P).eq_of_comp_eq hP.isLocallyInjective hB₁ hB₂ hEq u hEnd
  have h := congrArg (fun f : J → D ↦ (f o : ℂ)) hSame
  change β₁ 0 = β₂ 0 at h
  exact h0₁.symm.trans (h.trans h0₂)

/-- Construct the actual orbit obtained by repeatedly lifting an original
based loop, starting at the zero velocity. Each step advances physical
velocity radius by at most the original physical length of the loop. -/
theorem exists_iterates_of_original_loop
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R : ℝ}
    (hK : 0 < K) (hR : 0 < R) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) {p : M}
    {γ : ℝ → M} (hγ : IsC1Curve A γ) (h0 : γ 0 = p) (h1 : γ 1 = p)
    {N : ℕ} (hBudget : (N : ℝ) * (∫ s in (0 : ℝ)..1, curveSpeed w γ s) < R) :
    ∃ x : ℕ → ℂ, x 0 = 0 ∧
      (∀ n ≤ N, exponential w p (x n) = p ∧
        Real.sqrt (pointWeight w p) * ‖x n‖ ≤ (n : ℝ) * ∫ s in (0 : ℝ)..1, curveSpeed w γ s) ∧
      ∀ n < N, OriginalLiftedPath w (p := p) R γ (x n) (x (n + 1)) := by
  let ℓ := ∫ s in (0 : ℝ)..1, curveSpeed w γ s
  have hℓ : 0 ≤ ℓ := intervalIntegral.integral_nonneg zero_le_one (fun s _ ↦ by
    unfold curveSpeed coordinateSpeed
    positivity)
  change (N : ℝ) * ℓ < R at hBudget
  change ∃ x : ℕ → ℂ, x 0 = 0 ∧
    (∀ n ≤ N, exponential w p (x n) = p ∧
      Real.sqrt (pointWeight w p) * ‖x n‖ ≤ (n : ℝ) * ℓ) ∧
    ∀ n < N, OriginalLiftedPath w (p := p) R γ (x n) (x (n + 1))
  induction N with
  | zero =>
    refine ⟨fun _ ↦ 0, rfl, ?_, fun n hn ↦ (Nat.not_lt_zero n hn).elim⟩
    intro n hn
    have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
    simp [hn', original_exponential_zero w hComplete]
  | succ n ih =>
    have hn : (n : ℝ) * ℓ < R :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hℓ).trans_lt hBudget
    obtain ⟨x, hx0, hxB, hxLift⟩ := ih hn
    have hStart : exponential w p (x n) = γ 0 := (hxB n le_rfl).1.trans h0.symm
    have hNextB : Real.sqrt (pointWeight w p) * ‖x n‖ + ℓ < R := by
      have hTmp := add_le_add_right (hxB n le_rfl).2 ℓ
      push_cast at hBudget
      linarith only [hTmp, hBudget]
    obtain ⟨β, hβ, hβ0, hβEq, hβD, hB⟩ := exists_original_exponential_path_lift w hw
      hComplete hK hR hShort hCurv p hγ hStart hNextB
    let y (i : ℕ) : ℂ := if i = n + 1 then β 1 else x i
    have ho : y 0 = 0 := by simp [y, hx0]
    have hn1 : y (n + 1) = β 1 := by simp [y]
    have he : y n = x n := by simp [y]
    refine ⟨y, ho, ?_, ?_⟩
    · intro i hi
      by_cases hEq : i = n + 1
      · subst i
        rw [hn1]
        have hEnd := hβEq (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
        have hEnd' : exponential w p (β 1) = p := hEnd.trans h1
        have hRad := hB 1 ⟨zero_le_one, le_rfl⟩
        push_cast
        exact ⟨hEnd', by linarith only [hRad, (hxB n le_rfl).2]⟩
      · have hi' : i ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hi hEq)
        simpa only [y, ite_eq_right hEq] using hxB i hi'
    · intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp hi
      rcases lt_or_eq_of_le hi' with hiN | rfl
      · have hiB : i ≠ n + 1 := hi.ne
        have hi1B : i + 1 ≠ n + 1 := by omega
        simpa only [y, ite_eq_right hiB, ite_eq_right hi1B] using hxLift i hiN
      · rw [he, hn1]
        exact ⟨β, hβ, hβ0, rfl, hβEq, hβD⟩

/-- In an orbit of the actual based return lifts, any repeated velocity
forces a positive iterate back to the initial velocity. -/
theorem original_loop_iteration_return_of_collision
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R : ℝ}
    (hK : 0 < K) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) {p : M} {γ : ℝ → M}
    {N : ℕ} {x : ℕ → ℂ}
    (hStep : ∀ n < N, OriginalLiftedPath w (p := p) R γ (x n) (x (n + 1)))
    {i j : ℕ} (hij : i < j) (hjN : j ≤ N) (hEq : x i = x j) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ x n = x 0 := by
  induction i generalizing j with
  | zero =>
    exact ⟨j, hij, hjN, hEq.symm⟩
  | succ i ih =>
    let k := j - 1
    have hk : k + 1 = j := Nat.sub_add_cancel (by omega)
    have hik : i < k := by omega
    have hkN : k < N := by omega
    have hiN : i < N := hik.trans hkN
    have hEq' : x (i + 1) = x (k + 1) := by simpa only [hk] using hEq
    have hkStep : OriginalLiftedPath w (p := p) R γ (x k) (x (i + 1)) := by
      rw [hEq']
      exact hStep k hkN
    have hStart := original_liftedPath_eq_starts_of_common_end w hw hComplete hK hShort hCurv
      (hStep i hiN) hkStep
    exact ih hik hkN.le hStart

end WP.V5.Geometry.ConformalNormal.MetricConstruction

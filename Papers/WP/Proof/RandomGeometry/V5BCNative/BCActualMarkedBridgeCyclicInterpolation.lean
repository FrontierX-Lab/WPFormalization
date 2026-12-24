import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeCyclicWord

/-! The genuine cyclic word interpolation and the continuous circular rotation coincide. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev Word (n : ℕ) := Fin n → ℕ × ℕ
private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩

private def segmentTime {n : ℕ} (m : Fin n) (θ : ArityTime) : ArityTime :=
  ⟨((m.val : ℝ) + (θ : ℝ)) / n,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) θ.2.1) (Nat.cast_nonneg _),
    (div_le_iff₀ (Nat.cast_pos.2 (Nat.zero_lt_of_lt m.isLt))).2
      (by
        have hm : ((m.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast m.isLt
        have hm' : (m.val : ℝ) + 1 ≤ (n : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one] using hm
        exact (add_le_add le_rfl θ.2.2).trans (by simpa only [one_mul] using hm'))⟩

private theorem shifted_segment_phase {n : ℕ} (k m : Fin n) (θ : ArityTime) :
    ((actualMarkedBridgeArityGridTime k.isLt.le : ℝ) : Circle) + (segmentTime m θ : ℝ) =
      ((segmentTime (k + m) θ : ℝ) : Circle) := by
  let j := k + m
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hj : j.val = (k.val + m.val) % n := rfl
  change (((k.val : ℝ) / (n : ℝ)) : Circle) +
    ((((m.val : ℝ) + (θ : ℝ)) / (n : ℝ)) : Circle) =
    ((((j.val : ℝ) + (θ : ℝ)) / (n : ℝ)) : Circle)
  rw [← AddCircle.coe_add]
  by_cases h : k.val + m.val < n
  · rw [hj, Nat.mod_eq_of_lt h, Nat.cast_add]
    congr 1
    ring
  · have hSmall : k.val + m.val < 2 * n := by have := k.isLt; have := m.isLt; omega
    have hj' : j.val = k.val + m.val - n := by
      rw [hj, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hx : (k.val : ℝ) + (m.val : ℝ) = (j.val : ℝ) + n := by
      exact_mod_cast (by omega : k.val + m.val = j.val + n)
    have he : (k.val : ℝ) / n + ((m.val : ℝ) + (θ : ℝ)) / n =
        ((j.val : ℝ) + (θ : ℝ)) / n + 1 := by field_simp [hN]; linarith
    rw [he, AddCircle.coe_add_period]

private theorem centered_segment {n : ℕ} (x : Word n) (m : Fin n) (θ : ArityTime) :
    actualArityBridgeEndpointCentered (actualMarkedWordArityPath x) (segmentTime m θ) =
      (1 - (θ : ℝ)) * actualArityBridgeEndpointCentered (actualMarkedWordArityPath x)
        (actualMarkedBridgeArityGridTime m.isLt.le) +
      (θ : ℝ) * actualArityBridgeEndpointCentered (actualMarkedWordArityPath x)
        (actualMarkedBridgeArityGridTime (m := m.val + 1) m.isLt) := by
  have hn : 0 < n := Nat.zero_lt_of_lt m.isLt
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hTime : (n : ℝ) * (segmentTime m θ : ℝ) = (m.val : ℝ) + θ := by
    change (n : ℝ) * (((m.val : ℝ) + (θ : ℝ)) / n) = _
    field_simp [hN]
  let X := actualMarkedWordArityPath x
  let a := actualMarkedBridgeArityGridTime m.isLt.le
  let b := actualMarkedBridgeArityGridTime (m := m.val + 1) m.isLt
  let s := segmentTime m θ
  have hAff : (s : ℝ) = (1 - (θ : ℝ)) * (a : ℝ) + (θ : ℝ) * (b : ℝ) := by
    change ((m.val : ℝ) + (θ : ℝ)) / n =
      (1 - (θ : ℝ)) * ((m.val : ℝ) / n) + (θ : ℝ) * (((m.val + 1 : ℕ) : ℝ) / n)
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hX : X s = (1 - (θ : ℝ)) * X a + (θ : ℝ) * X b := by
    rw [actualMarkedWordArityPath_between_grids x s θ.2.1 θ.2.2 hTime,
      actualMarkedWordArityPath_grid hn m.isLt.le, actualMarkedWordArityPath_grid hn m.isLt]
  change X s - ((1 - (s : ℝ)) * X actualMarkedArityTimeZero + (s : ℝ) * X t₁) =
    (1 - (θ : ℝ)) * (X a - ((1 - (a : ℝ)) * X actualMarkedArityTimeZero + (a : ℝ) * X t₁)) +
      (θ : ℝ) * (X b - ((1 - (b : ℝ)) * X actualMarkedArityTimeZero + (b : ℝ) * X t₁))
  rw [hX, hAff]
  ring

private def startTime : ArityTime := ⟨0, le_rfl, zero_le_one⟩

private theorem segment_start {n : ℕ} (m : Fin n) :
    segmentTime m startTime = actualMarkedBridgeArityGridTime m.isLt.le :=
  Subtype.ext (by change ((m.val : ℝ) + 0) / n = (m.val : ℝ) / n; rw [add_zero])

private theorem segment_end {n : ℕ} (m : Fin n) :
    segmentTime m t₁ = actualMarkedBridgeArityGridTime (m := m.val + 1) m.isLt :=
  Subtype.ext (by change ((m.val : ℝ) + 1) / n = ((m.val + 1 : ℕ) : ℝ) / n; push_cast; rfl)

private theorem rotate_grid_all {n m : ℕ} (k : Fin n) (x : Word n) (hm : m ≤ n)
    (hEnd : (actualMarkedWordSum x).1 = -1) :
    actualArityBridgeCircularRotation (actualMarkedWordArityPath x)
      (actualMarkedBridgeArityGridTime k.isLt.le : ℝ) (actualMarkedBridgeArityGridTime hm) =
    actualArityBridgeEndpointCentered (actualMarkedWordArityPath (actualMarkedBridgeRotateWord k x))
      (actualMarkedBridgeArityGridTime hm) := by
  rcases lt_or_eq_of_le hm with h | he
  · exact actualMarkedBridgeRotateWord_circular_grid k ⟨m, h⟩ x hEnd
  · subst m
    have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
    have ht : actualMarkedBridgeArityGridTime (n := n) (m := n) le_rfl = t₁ := by
      apply Subtype.ext
      change (n : ℝ) / n = 1
      exact div_self (Nat.cast_ne_zero.2 hn.ne')
    rw [ht]
    have h := actualArityBridgeCircularRotation_endpoints (actualMarkedWordArityPath x)
      (actualMarkedBridgeArityGridTime k.isLt.le : ℝ)
    have hZ : actualArityBridgeCircularRotation (actualMarkedWordArityPath x)
        (actualMarkedBridgeArityGridTime k.isLt.le : ℝ) t₁ = 0 := h.2
    rw [hZ]
    let Y := actualMarkedWordArityPath (actualMarkedBridgeRotateWord k x)
    change 0 = Y t₁ - ((1 - 1) * Y actualMarkedArityTimeZero + 1 * Y t₁)
    ring

/-- The continuous circular rotation coincides at every physical time with interpolation of
the exact original cyclic shifted marked word, after subtracting its affine terminal slope. -/
theorem actualMarkedBridgeRotateWord_circular_path {n : ℕ} (k : Fin n) (x : Word n)
    (hEnd : (actualMarkedWordSum x).1 = -1) :
    actualArityBridgeCircularRotation (actualMarkedWordArityPath x)
      (actualMarkedBridgeArityGridTime k.isLt.le : ℝ) =
    actualArityBridgeEndpointCentered
      (actualMarkedWordArityPath (actualMarkedBridgeRotateWord k x)) := by
  ext t
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let T := (n : ℝ) * (t : ℝ)
  let m := ⌊T⌋₊
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hBound : T ≤ n := by simpa [T] using
    mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
  have hLower : (m : ℝ) ≤ T := Nat.floor_le hT
  have hUpper : T < (m : ℝ) + 1 := Nat.lt_floor_add_one T
  have hm : m ≤ n := by exact_mod_cast hLower.trans hBound
  by_cases he : m = n
  · have hT1 : t = actualMarkedBridgeArityGridTime (m := n) (n := n) le_rfl := by
      apply Subtype.ext
      change (t : ℝ) = (n : ℝ) / n
      exact (eq_div_iff hN).mpr (by simpa [T, mul_comm] using le_antisymm hBound (he ▸ hLower))
    rw [hT1]
    exact rotate_grid_all k x le_rfl hEnd
  · let i : Fin n := ⟨m, lt_of_le_of_ne hm he⟩
    let θ : ArityTime := ⟨T - (m : ℝ), sub_nonneg.2 hLower, by linarith⟩
    have ht : t = segmentTime i θ := by
      apply Subtype.ext
      change (t : ℝ) = ((m : ℝ) + (T - (m : ℝ))) / n
      rw [eq_div_iff hN]
      dsimp [T]
      ring
    rw [ht]
    let X := actualMarkedWordArityPath x
    let j := k + i
    let q : Circle := (actualMarkedBridgeArityGridTime k.isLt.le : ℝ)
    let R := actualArityBridgeCircularRotation X q
    let Y := actualMarkedWordArityPath (actualMarkedBridgeRotateWord k x)
    let a := actualMarkedBridgeArityGridTime i.isLt.le
    let b := actualMarkedBridgeArityGridTime (m := i.val + 1) i.isLt
    have hRead (r : ArityTime) : R (segmentTime i r) =
        actualArityBridgeEndpointCentered X (segmentTime j r) - actualArityBridgePeriodic X q := by
      change actualArityBridgePeriodic X (q + (segmentTime i r : ℝ)) -
        actualArityBridgePeriodic X q = _
      rw [shifted_segment_phase k i r, actualArityBridgePeriodic_apply]
    have hA := hRead startTime
    have hB := hRead t₁
    rw [segment_start, segment_start] at hA
    rw [segment_end, segment_end] at hB
    change R (segmentTime i θ) = actualArityBridgeEndpointCentered Y (segmentTime i θ)
    rw [hRead, centered_segment x j θ, centered_segment (actualMarkedBridgeRotateWord k x) i θ]
    have hl : R a = actualArityBridgeEndpointCentered Y a := rotate_grid_all k x i.isLt.le hEnd
    have hr : R b = actualArityBridgeEndpointCentered Y b := rotate_grid_all k x i.isLt hEnd
    rw [← hl, ← hr, hA, hB]
    ring

/-- The actual scalar interpolation of the original good rotated word, with its
terminal slope removed. -/
def actualMarkedBridgeGoodWordCenteredPath {n : ℕ} (hn : 0 < n) (x : Word n) : ArityPath :=
  actualArityBridgeEndpointCentered
    (actualMarkedWordArityPath
      (actualMarkedBridgeRotateWord (actualMarkedBridgeGoodRotation hn x) x))

/-- Applying continuous rotation to the actual good-root readout gives the exact centered
interpolation of the original good word, at every physical time. -/
theorem actualMarkedBridgeGoodWordCenteredPath_eq_rotation {n : ℕ} (hn : 0 < n)
    (x : Word n) (hEnd : (actualMarkedWordSum x).1 = -1) :
    actualMarkedBridgeGoodWordCenteredPath hn x =
      Function.uncurry actualArityBridgeCircularRotation (actualMarkedBridgeCycleRootedPath hn x) :=
  (actualMarkedBridgeRotateWord_circular_path (actualMarkedBridgeGoodRotation hn x) x hEnd).symm

/-- The weak limit of the cyclic-root readout is the actual minimum rotation of the centered
Wiener bridge. On admissible original words the readout is the exact centered cyclic word path. -/
theorem actualMarkedBridgeCycleRootedProbability_rotated_limit
    (p : ProbabilityMeasure ArityPath) (z : ℕ → ℤ × ℤ) (d : ℝ)
    (hEnd : ∀ᶠ n in atTop, (z n).1 = -1)
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 (0, d))) :
    Tendsto
      (fun n => (actualMarkedBridgeCycleRootedProbability p n (z n)).map
        (Function.uncurry actualArityBridgeCircularRotation)) atTop
      (𝓝 (((actualMarkedBridgeWienerLaw 0).map actualArityBridgeAttachMinimum).map
        (Function.uncurry actualArityBridgeCircularRotation))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (actualMarkedBridgeCycleRootedProbability_joint_limit p z d hEnd hz)
    continuous_actualArityBridgeCircularRotation

end WP.V5.Brownian.BC.OrdinaryOffspring

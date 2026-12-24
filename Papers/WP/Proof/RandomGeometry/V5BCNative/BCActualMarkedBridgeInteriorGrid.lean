import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWienerFiniteIdentification

/-! Every finite ordered set of interior times comes from original physical block proportions. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set WithLp
open scoped Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev InteriorTime := Ioo (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)

def actualMarkedBridgeIncludeTime (t : InteriorTime) : ArityTime := ⟨t, t.2.1.le, t.2.2.le⟩

private theorem sum_adjacent_differences {m : ℕ} (v : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    (∑ i ∈ Finset.Iio j, if h : i.val < m then
      v (Fin.mk i.val h : Fin m).succ - v i else 0) = v j - v 0 := by
  induction j using Fin.induction with
  | zero =>
    have hEmpty : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
      ext i
      simp
    rw [hEmpty, Finset.sum_empty, sub_self]
  | succ j ih =>
    have hSet : Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) := by
      ext i
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def]
      rw [← Fin.val_inj]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hSet, Finset.sum_insert (by simp), ih]
    simp only [Fin.val_castSucc, dite_eq_left j.isLt, Fin.eta]
    ring

/-- Any increasing list of interior samples is a projection of an original proportional grid,
with an initial zero and a positive unused terminal interval. -/
theorem actualMarkedBridgeInteriorTime_exists_proportions {m : ℕ}
    (t : Fin m → InteriorTime) (ht : StrictMono t) :
    ∃ (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 < a i) (hA : ∑ i, a i < 1),
      ∀ j : Fin m, actualMarkedBridgeProportionalTime a (fun i => (ha i).le) hA.le j.succ =
        actualMarkedBridgeIncludeTime (t j) := by
  let v : Fin (m + 1) → ℝ := Fin.cons 0 (fun j => (t j : ℝ))
  have h0 : v 0 = 0 := Fin.cons_zero _ _
  have hVs (i : Fin m) : v i.succ = (t i : ℝ) := Fin.cons_succ _ _ _
  have hv : StrictMono v := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    rw [hVs]
    by_cases hi : i.val = 0
    · have h : i.castSucc = (0 : Fin (m + 1)) := Fin.ext hi
      rw [h, h0]
      exact (t i).2.1
    · let j : Fin m := ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      have hEq : i.castSucc = j.succ := Fin.ext (by dsimp [j]; omega)
      rw [hEq, hVs]
      exact ht (show j < i from by change i.val - 1 < i.val; omega)
  have hEnd : v (Fin.last m) < 1 := by
    by_cases hm : m = 0
    · subst m
      have h : Fin.last 0 = (0 : Fin (0 + 1)) := Fin.ext rfl
      rw [h, h0]
      exact zero_lt_one
    · let j : Fin m := ⟨m - 1, by omega⟩
      have h : Fin.last m = j.succ := Fin.ext (by dsimp [j]; omega)
      rw [h, hVs]
      exact (t j).2.2
  let L := (1 - v (Fin.last m)) / 2
  let a (i : Fin (m + 1)) :=
    if h : i.val < m then v (Fin.mk i.val h : Fin m).succ - v i else L
  have ha (i : Fin (m + 1)) : 0 < a i := by
    unfold a
    split
    · rename_i hi
      exact sub_pos.mpr (hv (show i < (Fin.mk i.val hi : Fin m).succ from Nat.lt_succ_self _))
    · exact half_pos (sub_pos.mpr hEnd)
  have hA : ∑ i, a i < 1 := by
    have hSet : insert (Fin.last m) (Finset.Iio (Fin.last m)) = Finset.univ := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true]
      exact (le_or_gt i (Fin.last m)).elim (fun h => h.eq_or_lt) fun h =>
        (not_lt_of_ge (Fin.le_last i) h).elim
    have hAcc : (∑ i ∈ Finset.Iio (Fin.last m), a i) = v (Fin.last m) - v 0 := by
      rw [← sum_adjacent_differences v (Fin.last m)]
      apply Finset.sum_congr rfl
      intro i hi
      have h : i.val < m := by simpa only [Finset.mem_Iio, Fin.lt_def, Fin.val_last] using hi
      simp [a, h]
    rw [← hSet, Finset.sum_insert (by simp), hAcc, h0]
    have hL : a (Fin.last m) = L := by simp [a]
    rw [hL]
    dsimp [L]
    linarith
  refine ⟨a, ha, hA, fun j => ?_⟩
  apply Subtype.ext
  change (∑ i ∈ Finset.Iio j.succ, a i) = (t j : ℝ)
  rw [← hVs, ← sub_zero (v j.succ), ← h0, ← sum_adjacent_differences v]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i.val < j.val + 1 := by simpa only [Finset.mem_Iio, Fin.lt_def, Fin.val_succ] using hi
  have h : i.val < m := hlt.trans_le j.isLt
  simp [a, h]

/-- The original conditional arity path converges to the Wiener bridge on any increasing
finite collection of actual interior times. -/
theorem actualMarkedBridgeArity_interior_grid_limit {m : ℕ}
    (t : Fin m → InteriorTime) (ht : StrictMono t)
    (z : ℕ → ℤ × ℤ) {d : ℝ × ℝ}
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (z n)) atTop (𝓝 d))
    (f : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x,
      f (actualMarkedBridgeArityEvaluation (actualMarkedBridgeIncludeTime ∘ t) x)
        ∂actualMarkedBridgeArityPathLaw n (z n)) atTop
      (𝓝 (∫ x, f (actualMarkedBridgeArityEvaluation (actualMarkedBridgeIncludeTime ∘ t) x)
        ∂(actualMarkedBridgeWienerLaw d.1 : Measure ArityPath))) := by
  obtain ⟨a, ha, hA, htime⟩ := actualMarkedBridgeInteriorTime_exists_proportions t ht
  let P : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin m)) :=
    ⟨fun x => toLp 2 (fun i => x i.succ),
      (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
        (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) i.succ)⟩
  have h := actualMarkedBridgeArity_finite_dimensional_Wiener_limit m.succ_pos a ha hA z hz
    (f.compContinuous P)
  have hread (x : ArityPath) :
      P (actualMarkedBridgeArityEvaluation
        (actualMarkedBridgeProportionalTime a (fun i => (ha i).le) hA.le) x) =
      actualMarkedBridgeArityEvaluation (actualMarkedBridgeIncludeTime ∘ t) x := by
    ext i
    change x (actualMarkedBridgeProportionalTime a (fun i => (ha i).le) hA.le i.succ) =
      x (actualMarkedBridgeIncludeTime (t i))
    rw [htime i]
  simpa only [BoundedContinuousFunction.compContinuous_apply, hread] using h

end WP.V5.Brownian.BC.OrdinaryOffspring

import Papers.WP.Proof.Tight.JointCuspCells
import Papers.WP.Proof.Tight.JointSingletonObstruction

/-! Recovering all coefficients from the two tight pieces of a cuff.
The only disintegrations assumed below have positive cutting interval
and at least two free cusps in the parent. All finite subset counts,
sphere coefficients and the analytic summation are proved here. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspGluing

open Set Function MeasureTheory External Finset
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments PositiveConvolution BoundaryConvolution WP.TightMoments.StringFlow
open CuspDefect SingletonObstruction

variable {g p k : ℕ}

theorem flat (P : PsiTheory) (j : ℕ) (L : Fin 3 → ℝ) :
    physical P 0 j L = physical P 0 j (0 : Fin 3 → ℝ) := by
  have he : egf P 0 0 L = egf P 0 0 (0 : Fin 3 → ℝ) := by
    funext x
    rw [egf, egf, flow_box P 0 0 _ _ 0 (by decide), flow_box P 0 0 _ _ 0 (by decide)]
    apply sum_congr rfl
    intro b hb
    have hb₀ : b = 0 := by
      funext i
      exact Nat.eq_zero_of_le_zero ((mem_externalDegreeBox 3 0 b).mp hb i)
    simp [hb₀, monomial, powerWeight]
  rw [physical, physical, he]

theorem by_card (k : ℕ) (f : ℕ → ℝ) :
    ∑ J : Finset (Fin k), f J.card =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * f j := by
  rw [← Finset.powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro j _
  rw [sum_powersetCard _ _ f, card_univ, Fintype.card_fin, nsmul_eq_mul]

def sphere (a t : ℝ) := ![a, t, 0]

lemma sphere_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (i : Fin 3) :
    0 ≤ sphere a t i := by
  fin_cases i
  · exact ha
  · exact ht
  · exact le_rfl

def CellIntegral (hs : Stable g p) (L : Fin p → ℝ) (k : ℕ)
    (i : Fin p) (J : Finset (Fin k)) : Prop :=
  CuspCells.volume hs k L (i, J) =
    ∫ t in 0..L i, t * tightVolume jointTightRegions 0 3 J.card (sphere (L i) t)
      (fun _ => 0) * tightVolume jointTightRegions g p (k - J.card)
      (Function.update L i t) (fun _ => 0)

lemma zero_cell (hs : Stable g p) (L : Fin p → ℝ) (k : ℕ)
    (i : Fin p) (J : Finset (Fin k)) (hi : L i = 0) :
    CellIntegral hs L k i J := by
  have he : CuspCells.region hs k L (i, J) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro X h
    obtain ⟨c, _, ht, hle⟩ := CuspCells.hit hs k L (i, J) X h
    exact (not_le.mpr ht) (hle.trans hi.le)
  simp [CellIntegral, CuspCells.volume, he, hi]

/-- The second alternative concerns only cuts in the planar piece. -/
def Needed (G P N g p m : ℕ) : Prop :=
  (g = G ∧ P ≤ p ∧ p + m ≤ P + N) ∨ (g = 0 ∧ 3 ≤ p ∧ p + m ≤ 3 + N)

def CellsThrough (G P N : ℕ) : Prop :=
  ∀ g p k : ℕ, Needed G P N g p (k + 1) → 0 < k → ∀ (hs : Stable g p)
    (L : Fin p → ℝ), (∀ i, 0 ≤ L i) → ∀ i, 0 < L i → ∀ J, CellIntegral hs L k i J

def AtOrder (g p j : ℕ) : Prop :=
  ∀ (_hs : Stable g p) (L : Fin p → ℝ), (∀ i, 0 ≤ L i) →
    tightVolume jointTightRegions g p j L (fun _ => 0) = physical jointTheory g j L

theorem sphere_volume (j : ℕ) (hj : AtOrder 0 3 j)
    (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume jointTightRegions 0 3 j L (fun _ => 0) = volumeModel jointTheory 0 (j + 3) := by
  have hs : Stable 0 3 := by decide
  rw [hj hs L hL, flat, ← hj hs 0 (fun _ => le_rfl), joint_cusp_volume _ _ _ hs,
    Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry 0 (3 + j)
      (by unfold Stable; omega), Nat.add_comm 3 j]

theorem reduced_cell (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (k : ℕ) (i : Fin p) (J : Finset (Fin k))
    (hc : CellIntegral hs L k i J) (hj : AtOrder 0 3 J.card) :
    CuspCells.volume hs k L (i, J) =
      volumeModel jointTheory 0 (J.card + 3) *
        ∫ t in 0..L i, t * tightVolume jointTightRegions g p (k - J.card)
          (Function.update L i t) (fun _ => 0) := by
  rw [hc, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (hL i), intervalIntegral.integral_of_le (hL i)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [sphere_volume _ hj _ (sphere_nonneg (hL i) ht.1.le)]
  ring

theorem from_cells (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (k : ℕ) (hc : ∀ i, 0 < L i → ∀ J, CellIntegral hs L k i J)
    (hj : ∀ j ≤ k, AtOrder 0 3 j) : ObstructionIntegral g p k L := by
  unfold ObstructionIntegral
  rw [CuspCells.split_mass hs k L hL]
  let f := fun (i : Fin p) (j : ℕ) => volumeModel jointTheory 0 (j + 3) *
    ∫ t in 0..L i, t * tightVolume jointTightRegions g p (k - j) (Function.update L i t)
      (fun _ => 0)
  calc
    _ = ∑ i, ∑ J : Finset (Fin k), f i J.card := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro J _
      apply reduced_cell hs L hL k i J _ (hj _ (by simpa using card_le_univ J))
      rcases (hL i).eq_or_lt with hi | hi
      · exact zero_cell hs L k i J hi.symm
      · exact hc i hi J
    _ = _ := by
      simp_rw [by_card]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      exact (mul_assoc _ _ _).symm

/-- Every lower-order term is evaluated either on an added protected
cusp, a replacement cuff, or the genus zero piece with three protected ends. -/
theorem step (hs : Stable g p) (k : ℕ)
    (hadd : AtOrder g (p + 1) k) (hout : ∀ m ≤ k, AtOrder g p m)
    (hi : ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) → ObstructionIntegral g p k L) :
    AtOrder g p (k + 1) := by
  intro _ L hL
  have he := hi L hL
  unfold ObstructionIntegral at he
  rw [eq_sub_of_add_eq (tight_step hs L hL k), he, physical_succ jointTheory g k hs,
    physical_suffix, hadd (by unfold Stable at *; omega) _ (append_nonneg L hL 1)]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (hL i), intervalIntegral.integral_of_le (hL i)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [hout _ (Nat.sub_le k j) hs _ (replace_nonneg L hL i t ht.1.le)]

theorem all_orders {G P N : ℕ} (hc : CellsThrough G P N) (m : ℕ)
    (h : Needed G P N g p m) : AtOrder g p m := by
  induction m using Nat.strong_induction_on generalizing g p with
  | h m ih =>
    cases m with
    | zero => exact fun hs L hL => none_volume hs L hL
    | succ k =>
      by_cases hk : k = 0
      · subst k
        exact fun hs L hL => one_volume hs L hL
      intro hs L hL
      refine step hs k (ih k (by omega) ?_) (fun j hj => ih j (by omega) ?_)
        (fun A hA => from_cells hs A hA k (hc g p k h (by omega) hs A hA) ?_) hs L hL
      · unfold Needed at *
        omega
      · unfold Needed at *
        omega
      intro j hj
      apply ih j (by omega)
      unfold Needed at *
      omega

theorem obstruction {N : ℕ} (hc : CellsThrough g p N) (hk : k + 1 ≤ N)
    (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ObstructionIntegral g p k L := by
  by_cases h : k = 0
  · subst k
    exact obstruction_integral hs L hL
  refine from_cells hs L hL k (hc g p k ?_ (by omega) hs L hL) ?_
  · exact Or.inl ⟨rfl, le_rfl, by omega⟩
  intro j hj
  exact all_orders hc j (Or.inr ⟨rfl, le_rfl, by omega⟩)

theorem coefficient (hc : CellsThrough g p k) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume jointTightRegions g p k L (fun _ => 0) /
      ((2 * Real.pi ^ 2 : ℝ) ^ (dimension g p + k) * (k.factorial : ℝ)) =
      realCoeff (momentTightG jointTheory g p L) k := by
  rw [all_orders hc k (Or.inl ⟨rfl, le_rfl, le_rfl⟩) hs L hL, physical_coefficient]
  field_simp

theorem insertion (hc : ∀ N, CellsThrough g p N) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    tightGeneratingFunction jointTightRegions g p L (XR Y) =
      tightShiftedPolynomial jointTheory g p Y L := by
  exact joint_insertion_of_nonzero_coefficients g p hs L hL
    (fun _ k _ => coefficient (hc k) hs L hL) Y hY

end WP.V5.GenuineChildCut.CuspGluing
end

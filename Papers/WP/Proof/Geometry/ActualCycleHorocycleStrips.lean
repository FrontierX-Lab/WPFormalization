import Papers.WP.Proof.Geometry.PeriodicIntervalChains
import Papers.WP.Proof.Geometry.ActualDirichletTileMeasures

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- The original right support coordinate in each original transported cycle frame. -/
def cycleStripEndpoint (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ)) (k : ℕ) : ℝ :=
  idealCornerRight Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)
    (actualVertexCycleFrame Γ hf o F hD i P k)

/-- Actual integer translates of the actual inverse cycle words, in their genuine order. -/
def periodicCycleTile (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (k : ℕ) (t : ℤ) : Γ :=
  (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i))^t *
    (actualVertexWord Γ hf o F hD i k)⁻¹

/-- One genuine height suffices for every actual tile in the first whole cycle. -/
theorem exists_cycle_base_strips (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ k : ℕ, k < actualVertexPeriod Γ hf o F hD i →
      ∀ u : ℍ, Y < u.im →
        (P • u ∈ dirichletTile Γ o (actualVertexWord Γ hf o F hD i k)⁻¹ ↔
          u.re ∈ Icc (cycleStripEndpoint Γ hf o F hD i P (k+1))
            (cycleStripEndpoint Γ hf o F hD i P k)) := by
  classical
  let m := actualVertexPeriod Γ hf o F hD i
  have hm : 0 < m := actualVertexPeriod_pos Γ hf o F hD i
  have hdata (k : Fin m) := (exists_ideal_corner_high_strip Γ hf o F hD
    ((actualVertexCycle Γ hf o F hD)^[k.val] i) (actualVertexCycleFrame Γ hf o F hD i P k.val)
      (actualVertexCycleFrame_pole Γ hf o F hD i P hPole k.val)).2
  choose H hH hstrip using hdata
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let Y := max 1 ((Finset.univ : Finset (Fin m)).sup' hne H)
  have hY : 0 < Y := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)
  refine ⟨Y, hY, ?_⟩
  intro k hk u hu
  let j : Fin m := ⟨k, hk⟩
  have hle : H j ≤ Y := (Finset.le_sup' H (Finset.mem_univ j)).trans (le_max_right _ _)
  have hsmall : H j < u.im := lt_of_le_of_lt hle hu
  have hc := hstrip j (actualVertexCycleFrame Γ hf o F hD i P k • u)
    (by
      change H j < ((actualVertexCycleFrame Γ hf o F hD i P k)⁻¹ •
        (actualVertexCycleFrame Γ hf o F hD i P k • u)).im
      rw [inv_smul_smul]
      exact hsmall)
  dsimp only [j] at hc
  simp only [inv_smul_smul] at hc
  have he : cycleStripEndpoint Γ hf o F hD i P (k+1) =
      idealCornerLeft Γ o F hD ((actualVertexCycle Γ hf o F hD)^[k] i)
        (actualVertexCycleFrame Γ hf o F hD i P k) :=
    actualIdealCycle_right_succ Γ hf o F hD i P k
  rw [← he] at hc
  change _ ↔ u.re ∈ Icc _ _
  rw [dirichletTile, mem_smul_set_iff_inv_smul_mem, inv_inv]
  change (actualVertexWord Γ hf o F hD i k : SL(2, ℝ)) • (P • u) ∈ dirichletCell Γ o ↔ _
  simpa only [cycleStripEndpoint, actualVertexCycleFrame, mul_smul, mem_Icc] using hc

/-- The actual returned frame shifts the original right support by precisely the signed
horizontal displacement of the actual whole-cycle word. Equality follows from two true
high strips of the SAME D, tested at their actual endpoints. -/
theorem cycle_endpoint_period_shift (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) (s : ℝ)
    (hform : inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        unipotent s ∨
      inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        -unipotent s) :
    cycleStripEndpoint Γ hf o F hD i P (actualVertexPeriod Γ hf o F hD i) =
      cycleStripEndpoint Γ hf o F hD i P 0 - s := by
  let m := actualVertexPeriod Γ hf o F hD i
  let Q := actualVertexCycleFrame Γ hf o F hD i P m
  have hp : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I := by
    have hh := actualVertexCycleFrame_pole Γ hf o F hD i P hPole m
    rw [actualVertexCycle_period] at hh
    exact hh
  obtain ⟨hw0, Y0, hY0, hc0⟩ := exists_ideal_corner_high_strip Γ hf o F hD i P hPole
  obtain ⟨hwm, Ym, hYm, hcm⟩ := exists_ideal_corner_high_strip Γ hf o F hD i Q hp
  let H := max Y0 Ym+1
  have hH0 : Y0 < H := by dsimp only [H]; linarith [le_max_left Y0 Ym]
  have hHm : Ym < H := by dsimp only [H]; linarith [le_max_right Y0 Ym]
  have hH : 0 < H := hY0.trans hH0
  let u (x : ℝ) : ℍ := ⟨⟨x, H⟩, hH⟩
  have hact (x : ℝ) : Q • u x = P • (s +ᵥ u x) := by
    dsimp only [Q, actualVertexCycleFrame]
    rw [mul_smul]
    simpa only [zpow_one, Int.cast_one, one_mul] using framed_parabolic_zpow P
      (actualVertexWord Γ hf o F hD i m) s hform (1:ℤ) (u x)
  have hleft : idealCornerRight Γ o F hD i Q ≤ idealCornerRight Γ o F hD i P-s := by
    let x := idealCornerRight Γ o F hD i Q
    have hz : Q • u x ∈ dirichletCell Γ o := (hcm (Q • u x)
      (by simpa [u] using hHm)).mpr
        (by simp only [inv_smul_smul]; exact ⟨hwm.le, le_rfl⟩)
    have hh := (hc0 (Q • u x) (by rw [hact, inv_smul_smul]; simpa [u] using hH0)).mp hz
    rw [hact, inv_smul_smul] at hh
    change _ ≤ s+x ∧ s+x ≤ _ at hh
    linarith [hh.2]
  have hright : idealCornerRight Γ o F hD i P-s ≤ idealCornerRight Γ o F hD i Q := by
    let x := idealCornerRight Γ o F hD i P-s
    have hz : P • (s +ᵥ u x) ∈ dirichletCell Γ o :=
      (hc0 (P • (s +ᵥ u x)) (by rw [inv_smul_smul]; simpa [u] using hH0)).mpr (by
        rw [inv_smul_smul]
        change _ ≤ s+x ∧ s+x ≤ _
        dsimp only [x]
        constructor <;> linarith [hw0])
    have hh := (hcm (Q • u x) (by rw [inv_smul_smul]; simpa [u] using hHm)).mp (hact x ▸ hz)
    rw [inv_smul_smul] at hh
    change _ ≤ x ∧ x ≤ _ at hh
    exact hh.2
  have hrm : cycleStripEndpoint Γ hf o F hD i P m = idealCornerRight Γ o F hD i Q := by
    unfold cycleStripEndpoint
    rw [actualVertexCycle_period]
  have hr0 : cycleStripEndpoint Γ hf o F hD i P 0 = idealCornerRight Γ o F hD i P := by
    simp only [cycleStripEndpoint, Function.iterate_zero_apply, actualVertexCycleFrame_zero]
  rw [hrm, hr0]
  exact le_antisymm hleft hright

/-- The period has the strict positive sign dictated by the actual ν orientation. -/
theorem cycle_shift_positive (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) (s : ℝ)
    (hform : inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        unipotent s ∨
      inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        -unipotent s) : 0 < s := by
  have hh := actualIdealCycle_right_strictAnti Γ hf o F hD i P hPole
    (actualVertexPeriod_pos Γ hf o F hD i)
  change cycleStripEndpoint Γ hf o F hD i P (actualVertexPeriod Γ hf o F hD i) <
    cycleStripEndpoint Γ hf o F hD i P 0 at hh
  rw [cycle_endpoint_period_shift Γ hf o F hD i P hPole s hform] at hh
  linarith

/-- Every integer translate of every first-cycle tile has its exact original high strip
on one common height. All signed SL representatives act by the same true horizontal
translation; no periodic cover is assumed. -/
theorem exists_periodic_cycle_strips (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (P : SL(2, ℝ))
    (hPole : orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) (s : ℝ)
    (hform : inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        unipotent s ∨
      inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
        -unipotent s) :
    0 < s ∧ cycleStripEndpoint Γ hf o F hD i P (actualVertexPeriod Γ hf o F hD i) =
      cycleStripEndpoint Γ hf o F hD i P 0 - s ∧
      ∃ Y : ℝ, 0 < Y ∧ ∀ k : ℕ, k < actualVertexPeriod Γ hf o F hD i →
        ∀ t : ℤ, ∀ u : ℍ, Y < u.im →
          (P • u ∈ dirichletTile Γ o (periodicCycleTile Γ hf o F hD i k t) ↔
            u.re ∈ Icc (cycleStripEndpoint Γ hf o F hD i P (k+1)+(t : ℝ)*s)
              (cycleStripEndpoint Γ hf o F hD i P k+(t : ℝ)*s)) := by
  obtain ⟨Y, hY, hbase⟩ := exists_cycle_base_strips Γ hf o F hD i P hPole
  refine ⟨cycle_shift_positive Γ hf o F hD i P hPole s hform,
    cycle_endpoint_period_shift Γ hf o F hD i P hPole s hform, Y, hY, ?_⟩
  intro k hk t u hu
  let W := actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)
  let v : ℍ := (-(t : ℝ)*s) +ᵥ u
  have hv : Y < v.im := by simpa only [v, UpperHalfPlane.vadd_im] using hu
  have hc := hbase k hk v hv
  have hmove : ((W^t)⁻¹ : Γ) • (P • u) = P • v := by
    change ((W : SL(2, ℝ))^t)⁻¹ • (P • u) = _
    rw [← zpow_neg]
    simpa only [v, Int.cast_neg, neg_mul] using framed_parabolic_zpow P W s hform (-t) u
  change P • u ∈ (W^t * (actualVertexWord Γ hf o F hD i k)⁻¹) • dirichletCell Γ o ↔ _
  rw [mem_smul_set_iff_inv_smul_mem, mul_inv_rev, inv_inv, mul_smul, hmove]
  rw [dirichletTile, mem_smul_set_iff_inv_smul_mem, inv_inv] at hc
  rw [hc]
  change (cycleStripEndpoint Γ hf o F hD i P (k+1) ≤ -(t : ℝ)*s+u.re ∧
      -(t : ℝ)*s+u.re ≤ cycleStripEndpoint Γ hf o F hD i P k) ↔
    (cycleStripEndpoint Γ hf o F hD i P (k+1)+(t : ℝ)*s ≤ u.re ∧
      u.re ≤ cycleStripEndpoint Γ hf o F hD i P k+(t : ℝ)*s)
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

end WP.Geometry.HyperbolicDirichlet

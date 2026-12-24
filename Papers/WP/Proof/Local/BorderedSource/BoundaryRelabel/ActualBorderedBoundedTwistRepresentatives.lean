import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldChartMeasure
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredIntegralCuffAction

/-! Actual integral Dehn twists reduce the original twists on every fixed
boundary-length slice without changing the underlying moduli point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedWP

open MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.BoundaryRelabelProposal

section Measurable

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ}
  (F₀ : MeasurablePhysicalFNCoordinates D (fun _ => 0)) (Z₀ : ZeroSliceIdentification P)
  (M : GeometricMarkingGroup P) (B₀ : InversePrecompositionAction P (fun _ => 0) M)
  (F : MeasurablePhysicalFNCoordinates D L) (B : InversePrecompositionAction P L M)

local notation "I" => Fin (pantsDimension g n)
local notation "Q" => MarkedClass P L

include F₀ Z₀ M B₀ B in
private theorem exists_actual_bordered_measurable_single_twist_reduction (x : Q) (i : I) :
    ∃ y : Q, forgetMarking P L y = forgetMarking P L x ∧
      (F.chart y).val.1 = (F.chart x).val.1 ∧
      0 ≤ (F.chart y).val.2 i ∧ (F.chart y).val.2 i < (F.chart x).val.1 i ∧
      ∀ j : I, j ≠ i → (F.chart y).val.2 j = (F.chart x).val.2 j := by
  classical
  let p := (F.chart x).val
  let m : ℤ := -⌊p.2 i / p.1 i⌋
  obtain ⟨k,hk,_⟩ := exists_original_measured_integral_cuff_action
    F₀ Z₀ M B₀ i m
  let a := mappingClassOf P M k⁻¹
  let y := move P L B a x
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  have hx : toMarkedClass ρ = x := hρ
  have hCoord := original_integral_cuff_words_move_on_bordered_slice F B i m k hk ρ
  have hLen := F.actualLength ρ i
  rw [hx] at hCoord hLen
  have hLen' : (F.chart x).val.1 i = physicalLength (ρ.val.hom (D.axis i).deck) := hLen
  rw [← hLen'] at hCoord
  have hValues := congrArg (fun q : PositiveFNDomain g n => q.val) hCoord
  change (F.chart y).val = (p.1, fun j => p.2 j + if j = i then m • p.1 i else 0) at hValues
  have hLengths := congrArg (fun q : FNCoordinateSpace g n => q.1) hValues
  have hTwist (j : I) :
      (F.chart y).val.2 j = p.2 j + if j = i then m • p.1 i else 0 :=
    congrFun (congrArg (fun q : FNCoordinateSpace g n => q.2) hValues) j
  have hTwistI : (F.chart y).val.2 i = p.2 i + (m : ℝ) * p.1 i := by
    simpa [zsmul_eq_mul] using hTwist i
  have hi : 0 < p.1 i := (F.chart x).property i
  have hfloor := (le_div_iff₀ hi).mp (Int.floor_le (p.2 i / p.1 i))
  have hlt := (div_lt_iff₀ hi).mp (Int.lt_floor_add_one (p.2 i / p.1 i))
  refine ⟨y, ((B.orbit_fibres x y).mpr ⟨a,rfl⟩).symm, hLengths, ?_, ?_, ?_⟩
  · rw [hTwistI]
    simp only [m, Int.cast_neg, neg_mul]
    linarith
  · rw [hTwistI]
    simp only [m, Int.cast_neg, neg_mul]
    change p.2 i + -(↑⌊p.2 i / p.1 i⌋ * p.1 i) < p.1 i
    linarith
  · intro j hj
    simpa [hj] using hTwist j

include F₀ Z₀ M B₀ B in
/-- The original marked representative admits an actual marking change
that fixes all lengths and puts each twist in its physical half-open period. -/
theorem exists_actual_bordered_measurable_representative_with_bounded_twists (x : Q) :
    ∃ y : Q, forgetMarking P L y = forgetMarking P L x ∧
      (F.chart y).val.1 = (F.chart x).val.1 ∧
      ∀ i : I, 0 ≤ (F.chart y).val.2 i ∧ (F.chart y).val.2 i < (F.chart x).val.1 i := by
  classical
  have hReduce (S : Finset I) :
      ∃ y : Q, forgetMarking P L y = forgetMarking P L x ∧
        (F.chart y).val.1 = (F.chart x).val.1 ∧
        ∀ i ∈ S, 0 ≤ (F.chart y).val.2 i ∧ (F.chart y).val.2 i < (F.chart x).val.1 i := by
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨x,rfl,rfl,fun i hi => (Finset.notMem_empty i hi).elim⟩
    | insert i S hi ih =>
        obtain ⟨y,hy,hlen,htwist⟩ := ih
        obtain ⟨z,hz,hzlen,hzlo,hzhi,hzrest⟩ :=
          exists_actual_bordered_measurable_single_twist_reduction F₀ Z₀ M B₀ F B y i
        refine ⟨z,hz.trans hy,hzlen.trans hlen,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          exact ⟨hzlo, hzhi.trans_eq (congrFun hlen i)⟩
        · rw [hzrest j (fun h => hi (h ▸ hj))]
          exact htwist j hj
  obtain ⟨y,hy,hlen,htwist⟩ := hReduce Finset.univ
  exact ⟨y,hy,hlen,fun i => htwist i (Finset.mem_univ _)⟩

end Measurable

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ}
  (F₀ : ClassicalFNCoordinates D (fun _ => 0)) (Z₀ : ZeroSliceIdentification P)
  (M : GeometricMarkingGroup P) (B₀ : InversePrecompositionAction P (fun _ => 0) M)
  (F : ClassicalFNCoordinates D L) (B : InversePrecompositionAction P L M)

local notation "I" => Fin (pantsDimension g n)
local notation "Q" => MarkedClass P L

include F₀ Z₀ M B₀ B in
/-- The original marked representative admits an actual marking change
that fixes all lengths and puts each twist in its physical half-open period. -/
theorem exists_actual_bordered_representative_with_bounded_twists (x : Q) :
    ∃ y : Q, forgetMarking P L y = forgetMarking P L x ∧
      (F.chart y).val.1 = (F.chart x).val.1 ∧
      ∀ i : I, 0 ≤ (F.chart y).val.2 i ∧ (F.chart y).val.2 i < (F.chart x).val.1 i :=
  exists_actual_bordered_measurable_representative_with_bounded_twists
    (MeasurablePhysicalFNCoordinates.ofClassical F₀) Z₀ M B₀
    (MeasurablePhysicalFNCoordinates.ofClassical F) B x

include F₀ Z₀ B₀ in
/-- Uniform bounds on the original cuff lengths of orbit representatives
give finite actual orbifold mass on the fixed boundary-length slice. -/
theorem actual_bordered_orbifold_measure_finite_of_length_bound
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν)
    (bound : ℝ)
    (hCover : ∀ p : Moduli P L, ∃ x : Q,
      forgetMarking P L x = p ∧ ∀ i, (F.chart x).val.1 i ≤ bound) :
    ν univ ≠ ⊤ := by
  classical
  let p₀ : FNCoordinateSpace g n := (0,0)
  let p₁ : FNCoordinateSpace g n := (fun _ => bound, fun _ => bound)
  let coord (x : Q) := (F.chart x).val
  let S := coord ⁻¹' Icc p₀ p₁
  have hS : MeasurableSet S := measurableSet_Icc.preimage
    (measurable_subtype_coe.comp F.chart.continuous.measurable)
  have hBound : Bornology.IsBounded (coord '' S) :=
    (isCompact_Icc : IsCompact (Icc p₀ p₁)).isBounded.subset (image_preimage_subset _ _)
  apply orbifoldMeasureCharts_finite_of_bounded_representatives O S hS _ hBound
  apply eq_univ_of_forall
  intro p
  obtain ⟨x,hx,hℓ⟩ := hCover p
  obtain ⟨y,hy,hlen,ht⟩ :=
    exists_actual_bordered_representative_with_bounded_twists F₀ Z₀ M B₀ F B x
  refine ⟨y, ?_, hy.trans hx⟩
  change p₀ ≤ coord y ∧ coord y ≤ p₁
  refine ⟨⟨?_,fun i => (ht i).1⟩,⟨?_,fun i => (ht i).2.le.trans (hℓ i)⟩⟩
  · intro i
    exact ((F.chart y).property i).le
  · intro i
    exact (congrFun hlen i).trans_le (hℓ i)

end WP.V5.Local.BorderedWP

import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeWitnessGrowingBox
import Papers.WP.Proof.Critical.MovingEdgeBoundaryCost

/-! Conditional part of (K.11) for exceptional complement partitions.
The old physical lengths are inserted in the actual denominator and
numerator. The same comparison holds for every old length vector. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation
open WP.V5.DenseGeometry.LengthSimplex
open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal _root_.Topology Classical

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The conditional simplex integral for one actual complement cut orbit.
Old boundary lengths occupy their prescribed slots and the remaining
original cusp lengths are zero. -/
def conditionalComplementOrbitIntegral {g N ν r : ℕ}
    (o : T.Orbit g N ν) (hr : r ≤ N) (s : Fin r → ℝ) (B : ℝ) : ℝ≥0∞ :=
  let D := T.cut o
  let old := activeBoundaryLengths hr s
  T.coefficient o * ENNReal.ofReal
    (∫ x : Fin ν → ℝ in simplex ν B,
      ((∏ v, wpVolume G (D.genus v) (D.boundaryCount v) (markedLengths D old x v)) /
        wpVolume G g N old) * ∏ e, x e)


/-- Bound the weighted conditional simplex kernel by the normalized
unit-box integral of the same complement orbit. -/
theorem conditional_complement_orbit_integral_le_unit_box_mul
    (MI : MirzakhaniIntegration G H T) {g N ν r : ℕ}
    (hg : 3 ≤ g) (hN : 1 ≤ N) (hν : 1 ≤ ν) (hν₂ : ν ≤ 2)
    (o : T.Orbit g N ν) (hr : r ≤ N) (s : Fin r → ℝ) (S B : ℝ)
    (hS : 0 ≤ S) (hB : 0 ≤ B) (hs : ∀ i, s i ∈ Set.Icc 0 S) :
    conditionalComplementOrbitIntegral T o hr s B ≤
      ENNReal.ofReal (16*(Real.exp (r*S/2+B)*(1+B)^4)) *
        (∫⁻ X, T.orbitSum o (cutLengthTest ν 1) X ∂wpProbability G g N) := by
  let E := Real.exp (r*S/2+B)*(1+B)^4
  let J := ∫⁻ X, T.orbitSum o (cutLengthTest ν 1) X ∂wpProbability G g N
  have hE : 0 ≤ E := by positivity
  let D := T.cut o
  let W := (∏ v, cuspVolume G (D.genus v) (D.boundaryCount v))/cuspVolume G g N
  have hW : 0 ≤ W :=
    div_nonneg (prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
  have hK := moving_edge_boundary_cost_K10 D G g r hr (by unfold Stable; omega)
    (T.cut_stable o) s S B hS hB hs
  have hBPower : (1+B)^(2*ν) ≤ (1+B)^4 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hUpper : conditionalComplementOrbitIntegral T o hr s B ≤
      ENNReal.ofReal E * (T.coefficient o * ENNReal.ofReal W) := by
    unfold conditionalComplementOrbitIntegral
    dsimp only
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hK)).trans ?_
    have he : Real.exp (r*S/2+B)*(1+B)^(2*ν) ≤ E :=
      mul_le_mul_of_nonneg_left hBPower (Real.exp_pos _).le
    refine (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he hW))).trans_eq ?_
    rw [ENNReal.ofReal_mul hE]
    ac_rfl
  have hFour : (4:ℝ)^ν ≤ 16 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hν₂).trans_eq (by norm_num)
  refine hUpper.trans ((mul_le_mul' le_rfl
    (cut_orbit_cusp_mass_le_unit_box T MI hg hN hν o)).trans ?_)
  change ENNReal.ofReal E * (ENNReal.ofReal ((4:ℝ)^ν) * J) ≤ _
  rw [←mul_assoc,←ENNReal.ofReal_mul hE]
  have hCoeff := (mul_le_mul_of_nonneg_left hFour hE).trans_eq (mul_comm E 16)
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) le_rfl

/-- The non-surviving and marked exceptional partitions of the complement
satisfy the quantitative (K.11) conditional estimate. In particular this
covers a planar degree-two vertex and a planar leaf with at least three
total old ends. All complement genera and cusp allocations are summed. -/
theorem moving_edge_conditional_exceptional_graph_half_estimate_uniform
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ → ℕ,
      (∀ᶠ g in atTop, 1 ≤ N g ∧ (N g:ℝ) ≤ A*Real.sqrt g) →
      ∀ᶠ g in atTop, ∀ {ν : ℕ}, 1 ≤ ν → ν ≤ 2 →
      ∀ (hr : r ≤ N g) (s : Fin r → ℝ) (S B : ℝ),
        0 ≤ S → 0 ≤ B → (∀ i, s i ∈ Set.Icc 0 S) →
        (∑ j : ComplexIndex T (g:=g) (n:=N g) (r:=ν),
          conditionalComplementOrbitIntegral T (complexOrbit T j) hr s B) ≤
          ENNReal.ofReal (C*Real.exp (r*S/2+B)*(1+B)^4*(g:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨C,hC,hUnit⟩ := critical_boundedComplexCutFamilyCount_half_bounded_sequences
    T MI 2 1 zero_le_one A hA
  refine ⟨16*C,by positivity,?_⟩
  intro N hN
  filter_upwards [hN,hUnit N hN,eventually_ge_atTop (3:ℕ)] with g hNg hUg hg
  intro ν hν hν₂ hr s S B hS hB hs
  let E := Real.exp (r*S/2+B)*(1+B)^4
  let J (j : ComplexIndex T (g:=g) (n:=N g) (r:=ν)) :=
    ∫⁻ X, T.orbitSum (complexOrbit T j) (cutLengthTest ν 1) X ∂wpProbability G g (N g)
  have hE : 0 ≤ E := by positivity
  have hTerm (j : ComplexIndex T (g:=g) (n:=N g) (r:=ν)) :
      conditionalComplementOrbitIntegral T (complexOrbit T j) hr s B ≤
        ENNReal.ofReal (16*E) * J j := by
    exact conditional_complement_orbit_integral_le_unit_box_mul T MI hg hNg.1 hν hν₂
      (complexOrbit T j) hr s S B hS hB hs
  have hSum : ∑ j, J j =
      ∫⁻ X, badCutFamilyCount T ν 1 X + markedCutFamilyCount T ν 1 X
        ∂wpProbability G g (N g) := by
    unfold J
    rw [←lintegral_finsetSum _ (fun j _ =>
      MI.orbitSum_measurable (complexOrbit T j) _ (cutLengthTest_measurable ν 1))]
    apply lintegral_congr
    intro X
    rw [Fintype.sum_sum_type]
    simpa only [tsum_fintype,complexOrbit,Sum.elim_inl,Sum.elim_inr] using
      congrArg₂ (· + ·) (badCutOrbitIndex_tsum_eq T 1 X) (markedCutOrbitIndex_tsum_eq T 1 X)
  have hBox : ∑ j, J j ≤ ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) := by
    rw [hSum]
    refine (lintegral_mono (fun X => ?_)).trans hUg
    unfold boundedComplexCutFamilyCount
    exact single_le_sum (f := fun k => badCutFamilyCount T k 1 X + markedCutFamilyCount T k 1 X)
      (fun _ _ => zero_le) (mem_Icc.mpr ⟨hν,hν₂⟩)
  calc
    _ ≤ ∑ j, ENNReal.ofReal (16*E) * J j := sum_le_sum (fun j _ => hTerm j)
    _ = ENNReal.ofReal (16*E) * ∑ j, J j := (mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (16*E) * ENNReal.ofReal (C*(g:ℝ)^(-1/2:ℝ)) :=
      mul_le_mul' le_rfl hBox
    _ = _ := by rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [E]; ring

/-- The same numerical estimate on a chosen original sequence of
complement end counts. -/
theorem moving_edge_conditional_exceptional_graph_half_estimate
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (N : ℕ → ℕ)
    (A : ℝ) (hA : 0 < A)
    (hN : ∀ᶠ g in atTop, 1 ≤ N g ∧ (N g:ℝ) ≤ A*Real.sqrt g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ {ν : ℕ}, 1 ≤ ν → ν ≤ 2 →
      ∀ (hr : r ≤ N g) (s : Fin r → ℝ) (S B : ℝ),
        0 ≤ S → 0 ≤ B → (∀ i, s i ∈ Set.Icc 0 S) →
        (∑ j : ComplexIndex T (g:=g) (n:=N g) (r:=ν),
          conditionalComplementOrbitIntegral T (complexOrbit T j) hr s B) ≤
          ENNReal.ofReal (C*Real.exp (r*S/2+B)*(1+B)^4*(g:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨C,hC,h⟩ := moving_edge_conditional_exceptional_graph_half_estimate_uniform T MI r A hA
  exact ⟨C,hC,h N hN⟩

end WP.V5.Critical.DisjointPants

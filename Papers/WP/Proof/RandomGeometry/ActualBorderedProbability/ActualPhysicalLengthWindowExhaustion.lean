import Papers.WP.Proof.External.MirzakhaniIntegration
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Algebra.Order.Floor.Semiring

/-! Increasing physical length windows exhaust the unrestricted exact
nonnegative ordered integration law. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External

universe u v w z
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)

/-- The nonnegative test with a common physical upper length bound. -/
def orderedLengthWindowTest {r : ℕ} (F : (Fin r → ℝ) → ℝ≥0∞) (N : ℕ) :
    (Fin r → ℝ) → ℝ≥0∞ := {x | ∀ i, x i ≤ (N : ℝ)}.indicator F

private theorem exists_natural_length_window {r : ℕ} (x : Fin r → ℝ) :
    ∃ N : ℕ, ∀ i, x i ≤ (N : ℝ) := by
  let ceil (i : Fin r) := ⌈x i⌉₊
  refine ⟨Finset.univ.sup ceil,fun i => (Nat.le_ceil (x i)).trans ?_⟩
  exact_mod_cast (Finset.le_sup (f := ceil) (Finset.mem_univ i))

private theorem monotone_orderedLengthWindowTest {r : ℕ} (F : (Fin r → ℝ) → ℝ≥0∞) :
    Monotone (orderedLengthWindowTest F) := by
  intro m n hmn x
  by_cases hm : x ∈ {y | ∀ i, y i ≤ (m : ℝ)}
  · have hn : x ∈ {y | ∀ i, y i ≤ (n : ℝ)} :=
      fun i => (hm i).trans (Nat.cast_le.mpr hmn)
    rw [orderedLengthWindowTest,indicator_of_mem hm,orderedLengthWindowTest,indicator_of_mem hn]
  · rw [orderedLengthWindowTest,indicator_of_notMem hm]
    exact bot_le

private theorem iSup_orderedLengthWindowTest {r : ℕ} (F : (Fin r → ℝ) → ℝ≥0∞)
    (x : Fin r → ℝ) : (⨆ m : ℕ, orderedLengthWindowTest F m x) = F x := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases hx : x ∈ {y | ∀ j, y j ≤ (i : ℝ)}
    · rw [orderedLengthWindowTest,indicator_of_mem hx]
    · rw [orderedLengthWindowTest,indicator_of_notMem hx]
      exact bot_le
  · obtain ⟨N,hN⟩ := exists_natural_length_window x
    have hMem : x ∈ {y | ∀ i, y i ≤ (N : ℝ)} := hN
    exact le_iSup_of_le N (by rw [orderedLengthWindowTest,indicator_of_mem hMem])

/-- Summing over the exact original orbit commutes with increasing the
physical upper length bound to infinity. -/
theorem actual_orbitSum_iSup_length_windows {g n r : ℕ} (o : T.Orbit g n r)
    (F : (Fin r → ℝ) → ℝ≥0∞) (x : G.Moduli g n (fun _ => 0)) :
    T.orbitSum o F x = ⨆ N, T.orbitSum o (orderedLengthWindowTest F N) x := by
  let O := {q : Fin r → H.Primitive g n x // T.orbitMem o x q}
  let : MeasurableSpace O := ⊤
  let : MeasurableSingletonClass O := ⟨fun _ => trivial⟩
  let f (N : ℕ) (q : O) := orderedLengthWindowTest F N (fun i => H.length (q.val i))
  have hm : Monotone f := fun _ _ h q => monotone_orderedLengthWindowTest F h _
  have hMeas (N : ℕ) : Measurable (f N) := fun _ _ => trivial
  have he (q : O) : F (fun i => H.length (q.val i)) = (⨆ N, f N q) :=
    (iSup_orderedLengthWindowTest F _).symm
  change (∑' q : O, F (fun i => H.length (q.val i))) = ⨆ N, ∑' q : O, f N q
  simp_rw [he, ← lintegral_count]
  exact lintegral_iSup hMeas hm

private def positiveLengthWindow {r : ℕ} (N : ℕ) : Set (Fin r → ℝ) :=
  {x | ∀ i, 0 < x i ∧ x i ≤ (N : ℝ)}

private theorem iUnion_positiveLengthWindow {r : ℕ} :
    (⋃ N : ℕ, positiveLengthWindow (r := r) N) = {x | ∀ i, 0 < x i} := by
  ext x
  constructor
  · intro h i
    obtain ⟨N,hN⟩ := mem_iUnion.mp h
    exact (hN i).1
  · intro hx
    obtain ⟨N,hN⟩ := exists_natural_length_window x
    exact mem_iUnion.mpr ⟨N,fun i => ⟨hx i,hN i⟩⟩

private theorem positiveLengthWindow_mono {r : ℕ} : Monotone (positiveLengthWindow (r := r)) :=
  fun _ _ hmn _ hx i => ⟨(hx i).1,(hx i).2.trans (Nat.cast_le.mpr hmn)⟩

private theorem lintegral_orderedLengthWindow_iSup {r : ℕ} (J : (Fin r → ℝ) → ℝ≥0∞) :
    (⨆ N : ℕ, ∫⁻ x in positiveLengthWindow (r := r) N, J x * ∏ i, ENNReal.ofReal (x i)) =
      ∫⁻ x : Fin r → ℝ in {y | ∀ i, 0 ≤ y i}, J x * ∏ i, ENNReal.ofReal (x i) := by
  rw [← setLIntegral_iUnion_of_directed _ positiveLengthWindow_mono.directed_le,
    iUnion_positiveLengthWindow]
  let P : Set (Fin r → ℝ) := {x | ∀ i, 0 < x i}
  let Q : Set (Fin r → ℝ) := {x | ∀ i, 0 ≤ x i}
  let f (x : Fin r → ℝ) := J x * ∏ i, ENNReal.ofReal (x i)
  have eP : P = ⋂ i : Fin r, {x | 0 < x i} := by ext x; simp [P]
  have eQ : Q = ⋂ i : Fin r, {x | 0 ≤ x i} := by ext x; simp [Q]
  have hP : MeasurableSet P := eP.symm ▸ MeasurableSet.iInter fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply i)
  have hQ : MeasurableSet Q := eQ.symm ▸ MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (measurable_pi_apply i)
  change (∫⁻ x in P, f x) = ∫⁻ x in Q, f x
  rw [← lintegral_indicator hP, ← lintegral_indicator hQ]
  apply lintegral_congr
  intro x
  by_cases hp : x ∈ P
  · have hq : x ∈ Q := fun i => (hp i).le
    rw [indicator_of_mem hp, indicator_of_mem hq]
  · rw [indicator_of_notMem hp]
    by_cases hq : x ∈ Q
    · rw [indicator_of_mem hq]
      change ¬ ∀ i, 0 < x i at hp
      obtain ⟨i,hi⟩ := not_forall.mp hp
      have h0 : x i = 0 := le_antisymm (le_of_not_gt hi) (hq i)
      have hProd : ∏ j, ENNReal.ofReal (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
      simp [f,hProd]
    · rw [indicator_of_notMem hq]

/-- The exact finite physical window law yields the original unrestricted
ordered integration and its orbit measurability. -/
theorem actual_mirzakhaniIntegration_of_length_windows
    (hMeas : ∀ {g n r : ℕ} (o : T.Orbit g n r) (F : (Fin r → ℝ) → ℝ≥0∞), Measurable F →
      ∀ N : ℕ, Measurable (T.orbitSum o (orderedLengthWindowTest F N)))
    (hInt : ∀ {g n r : ℕ} (o : T.Orbit g n r), Stable g n → (g,n) ≠ (1,1) → (g,n) ≠ (2,0) →
      ∀ (F : (Fin r → ℝ) → ℝ≥0∞), Measurable F → ∀ N : ℕ,
      (∫⁻ x, T.orbitSum o (orderedLengthWindowTest F N) x ∂G.wpMeasure g n (fun _ => 0)) =
        T.coefficient o * ∫⁻ y in positiveLengthWindow (r := r) N,
          F y * ENNReal.ofReal ((T.cut o).volumeProduct G y) * ∏ i, ENNReal.ofReal (y i)) :
    MirzakhaniIntegration G H T where
  orbitSum_measurable o F hF := by
    have he : T.orbitSum o F = fun x => ⨆ N, T.orbitSum o (orderedLengthWindowTest F N) x :=
      funext (actual_orbitSum_iSup_length_windows T o F)
    rw [he]
    exact Measurable.iSup (f := fun N => T.orbitSum o (orderedLengthWindowTest F N))
      (fun N => hMeas o F hF N)
  orbit_integral o st h11 h20 F hF := by
    have hm : Monotone (fun N => T.orbitSum o (orderedLengthWindowTest F N)) := by
      intro i j hij x
      exact ENNReal.tsum_le_tsum fun q => monotone_orderedLengthWindowTest F hij _
    have he : T.orbitSum o F = fun x => ⨆ N, T.orbitSum o (orderedLengthWindowTest F N) x :=
      funext (actual_orbitSum_iSup_length_windows T o F)
    rw [he,lintegral_iSup (fun N => hMeas o F hF N) hm]
    simp_rw [hInt o st h11 h20 F hF]
    rw [← ENNReal.mul_iSup]
    exact congrArg (fun t => T.coefficient o * t)
      (lintegral_orderedLengthWindow_iSup
        (fun y => F y * ENNReal.ofReal ((T.cut o).volumeProduct G y)))

end WP.V5.GenuineChildCut

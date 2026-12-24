import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.ProjectedCircles

/-! The actual two-circle geometric event is Borel in the original counting
sigma, using two layers of genuine finite counting measures and no selector. -/

noncomputable section

open Set Topology MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.ConformalWitness.BasedLoops

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.Factorial WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.ConformalWitness

/-- A literal generator-pair test of the actual lifted paths and ALL bad
deck collisions; its measurable structure is the original counting sigma. -/
def goodPair (n : ℕ) (q : Configuration PSL2) (a : Fin 2 → PSL2) : Prop :=
  rootScreen n (a 0) ∧ rootScreen n (a 1) ∧
  noBad selfAllowed q (a 0) (a 0) ∧ noBad selfAllowed q (a 1) (a 1) ∧
  noBad crossAllowed q (a 0) (a 1)

theorem measurableSet_goodPair (n : ℕ) :
    MeasurableSet {p : Configuration PSL2 × (Fin 2 → PSL2) | goodPair n p.1 p.2} := by
  have h0 : Measurable (fun p : Configuration PSL2 × (Fin 2 → PSL2) => p.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have h1 : Measurable (fun p : Configuration PSL2 × (Fin 2 → PSL2) => p.2 1) :=
    (measurable_pi_apply 1).comp measurable_snd
  exact ((isClosed_rootScreen n).measurableSet.preimage h0).inter
    (((isClosed_rootScreen n).measurableSet.preimage h1).inter
      (((measurableSet_noBad isClosed_selfAllowed selfAllowed_nonempty).preimage
        (measurable_fst.prodMk (h0.prodMk h0))).inter
        (((measurableSet_noBad isClosed_selfAllowed selfAllowed_nonempty).preimage
          (measurable_fst.prodMk (h1.prodMk h1))).inter
          ((measurableSet_noBad isClosed_crossAllowed crossAllowed_nonempty).preimage
            (measurable_fst.prodMk (h0.prodMk h1))))))

def pairKernel : Kernel (Configuration PSL2) (Fin 2 → PSL2) where
  toFun q := countingPower q 2
  measurable' := measurable_countingPower 2

def pairMass (n : ℕ) (q : Configuration PSL2) : ℝ≥0∞ :=
  countingPower q 2 {a | goodPair n q a}

theorem measurable_pairMass (n : ℕ) : Measurable (pairMass n) := by
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := pairKernel)
    (measurableSet_goodPair n) (fun q => by
      change IsFiniteMeasure (countingPower q 2)
      infer_instance)

/-- This is the original surface geometry, before any counting test. -/
def geometricPair (Gamma : SurfaceGroup) (n : ℕ) : Prop :=
  ∃ a : Fin 2 → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧
    rootScreen n (a 0) ∧ rootScreen n (a 1) ∧
    parameterFibers Gamma selfAllowed (a 0) (a 0) ∧
    parameterFibers Gamma selfAllowed (a 1) (a 1) ∧
    parameterFibers Gamma crossAllowed (a 0) (a 1)

theorem geometricWitness_iff_goodPair (Gamma : SurfaceGroup) (n : ℕ) (a : Fin 2 → PSL2) :
    ((∀ i, a i ∈ Gamma.val.group) ∧ rootScreen n (a 0) ∧ rootScreen n (a 1) ∧
      parameterFibers Gamma selfAllowed (a 0) (a 0) ∧
      parameterFibers Gamma selfAllowed (a 1) (a 1) ∧
      parameterFibers Gamma crossAllowed (a 0) (a 1)) ↔
      (∀ i, a i ∈ (actualFullWindow Gamma (2 * n)).atoms) ∧
        goodPair n (actualFullWindow Gamma (2 * n)) a := by
  constructor
  · rintro ⟨ha, hs0, hs1, hf0, hf1, hfc⟩
    refine ⟨?_, hs0, hs1,
      (parameterFibers_iff_noBad Gamma selfAllowed n hs0 hs0).mp hf0,
      (parameterFibers_iff_noBad Gamma selfAllowed n hs1 hs1).mp hf1,
      (parameterFibers_iff_noBad Gamma crossAllowed n hs0 hs1).mp hfc⟩
    intro i
    have hs : rootScreen n (a i) := by fin_cases i <;> assumption
    obtain ⟨hm, hd⟩ := (mem_actualFullWindow Gamma n (a i)).mp
      (mem_window_of_rootScreen Gamma n (ha i) hs)
    exact (mem_actualFullWindow Gamma (2 * n) (a i)).mpr
      ⟨hm, hd.trans (by exact_mod_cast (show n ≤ 2 * n by omega))⟩
  · rintro ⟨ha, hs0, hs1, hn0, hn1, hnc⟩
    exact ⟨fun i => ((mem_actualFullWindow Gamma (2 * n) (a i)).mp (ha i)).1,
      hs0, hs1, (parameterFibers_iff_noBad Gamma selfAllowed n hs0 hs0).mpr hn0,
      (parameterFibers_iff_noBad Gamma selfAllowed n hs1 hs1).mpr hn1,
      (parameterFibers_iff_noBad Gamma crossAllowed n hs0 hs1).mpr hnc⟩

theorem geometricPair_iff_mass_nonzero (Gamma : SurfaceGroup) (n : ℕ) :
    geometricPair Gamma n ↔ pairMass n (actualFullWindow Gamma (2 * n)) ≠ 0 := by
  let q := actualFullWindow Gamma (2 * n)
  have hS : MeasurableSet {a : Fin 2 → PSL2 | goodPair n q a} :=
    (measurable_const.prodMk measurable_id) (measurableSet_goodPair n)
  change geometricPair Gamma n ↔ countingPower q 2 {a | goodPair n q a} ≠ 0
  rw [← hasTuple_iff_countingPower_ne_zero 2 _ hS q]
  exact exists_congr (geometricWitness_iff_goodPair Gamma n)

/-- An additional actual Borel geometric screen is counted on the SAME
witness pair, rather than combined with an unrelated existential witness. -/
theorem measurable_restrictedPairMass (n : ℕ) {P : Set (Fin 2 → PSL2)}
    (hP : MeasurableSet P) :
    Measurable (fun q : Configuration PSL2 => countingPower q 2 {a | goodPair n q a ∧ a ∈ P}) := by
  have hT : MeasurableSet {p : Configuration PSL2 × (Fin 2 → PSL2) |
      goodPair n p.1 p.2 ∧ p.2 ∈ P} :=
    (measurableSet_goodPair n).inter (hP.preimage measurable_snd)
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := pairKernel) hT (fun q => by
    change IsFiniteMeasure (countingPower q 2)
    infer_instance)

theorem geometricPairWith_iff_mass (Gamma : SurfaceGroup) (n : ℕ)
    (P : Set (Fin 2 → PSL2)) (hP : MeasurableSet P) :
    (∃ a : Fin 2 → PSL2,
      ((∀ i, a i ∈ Gamma.val.group) ∧ rootScreen n (a 0) ∧ rootScreen n (a 1) ∧
        parameterFibers Gamma selfAllowed (a 0) (a 0) ∧
        parameterFibers Gamma selfAllowed (a 1) (a 1) ∧
        parameterFibers Gamma crossAllowed (a 0) (a 1)) ∧ a ∈ P) ↔
      countingPower (actualFullWindow Gamma (2 * n)) 2
        {a | goodPair n (actualFullWindow Gamma (2 * n)) a ∧ a ∈ P} ≠ 0 := by
  let q := actualFullWindow Gamma (2 * n)
  have hS : MeasurableSet {a | goodPair n q a ∧ a ∈ P} :=
    ((measurable_const.prodMk measurable_id) (measurableSet_goodPair n)).inter hP
  rw [← hasTuple_iff_countingPower_ne_zero 2 _ hS q]
  apply exists_congr
  intro a
  simpa only [and_assoc, mem_ofPred_eq, q] using and_congr (geometricWitness_iff_goodPair Gamma n a)
    (Iff.rfl : a ∈ P ↔ a ∈ P)

/-- Actual quotient-circle geometry is recognized by one actual FULL window,
so its Borel proof does not assume a measurable choice of curves or surfaces. -/
theorem measurableSet_geometricPair (n : ℕ) :
    MeasurableSet {Gamma : SurfaceGroup | geometricPair Gamma n} := by
  have he : {Gamma : SurfaceGroup | geometricPair Gamma n} =
      {Gamma | pairMass n (actualFullWindow Gamma (2 * n)) ≠ 0} := by
    ext Gamma
    exact geometricPair_iff_mass_nonzero Gamma n
  rw [he]
  exact (measurableSet_eq_fun ((measurable_pairMass n).comp
    (measurable_actual_full_window (2 * n))) measurable_const).compl

theorem measurableSet_exists_geometricPair :
    MeasurableSet {Gamma : SurfaceGroup | ∃ n : ℕ, geometricPair Gamma n} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion measurableSet_geometricPair

end WP.V5.Local.ConformalWitness.BasedLoops

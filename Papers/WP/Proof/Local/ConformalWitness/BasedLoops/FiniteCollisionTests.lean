import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.CollisionScreens
import Papers.WP.Proof.Local.FiniteFactorial.CountingPower
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Actual finite bad-collision counts are jointly counting-sigma measurable,
and zero bad count is exactly the original quotient's parameter-fiber test. -/

noncomputable section

open Set Topology MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.ConformalWitness.BasedLoops

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.Factorial WP.V5.Local.Factorial.ExpectedProof

/-- The kernel is the real finite counting measure of the supplied original
configuration; the extra parameters do not change this measure. -/
def collisionKernel : Kernel (Configuration PSL2 × (PSL2 × PSL2)) PSL2 where
  toFun p := p.1.countingMeasure
  measurable' := measurable_countingMeasure.comp measurable_fst

def badMass (A : Set (unitInterval × unitInterval))
    (p : Configuration PSL2 × (PSL2 × PSL2)) : ℝ≥0∞ :=
  p.1.countingMeasure {g : PSL2 | (p.2, g) ∈ collisionBad A}

theorem measurable_badMass {A : Set (unitInterval × unitInterval)}
    (hA : IsClosed A) (hne : A.Nonempty) : Measurable (badMass A) := by
  let T : Set ((Configuration PSL2 × (PSL2 × PSL2)) × PSL2) :=
    {p | (p.1.2, p.2) ∈ collisionBad A}
  have hT : MeasurableSet T := (measurable_fst.snd.prodMk measurable_snd)
    (measurableSet_collisionBad hA hne)
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := collisionKernel) hT
    (fun p => by
      change IsFiniteMeasure p.1.countingMeasure
      infer_instance)

/-- Every supplied atom is checked, including identity and powers. -/
def noBad (A : Set (unitInterval × unitInterval)) (q : Configuration PSL2) (a b : PSL2) : Prop :=
  ∀ g ∈ q.atoms, ((a, b), g) ∉ collisionBad A

theorem countingMeasure_eq_zero_iff (q : Configuration PSL2) {B : Set PSL2}
    (hB : MeasurableSet B) : q.countingMeasure B = 0 ↔ ∀ g ∈ q.atoms, g ∉ B := by
  classical
  rw [countingMeasure_apply q B hB]
  constructor
  · intro h g hg hmem
    have hz := (Finset.sum_eq_zero_iff.mp h) ⟨g, hg⟩ (Finset.mem_univ _)
    exact one_ne_zero (by simpa only [ite_eq_left hmem] using hz)
  · intro h
    apply Finset.sum_eq_zero
    intro g _
    exact ite_eq_right (h g.val g.property)

theorem noBad_iff_badMass_zero {A : Set (unitInterval × unitInterval)}
    (hA : IsClosed A) (hne : A.Nonempty) (q : Configuration PSL2) (a b : PSL2) :
    noBad A q a b ↔ badMass A (q, (a, b)) = 0 := by
  exact (countingMeasure_eq_zero_iff q
    ((measurable_const.prodMk measurable_id) (measurableSet_collisionBad hA hne))).symm

theorem measurableSet_noBad {A : Set (unitInterval × unitInterval)}
    (hA : IsClosed A) (hne : A.Nonempty) :
    MeasurableSet {p : Configuration PSL2 × (PSL2 × PSL2) | noBad A p.1 p.2.1 p.2.2} := by
  have he : {p : Configuration PSL2 × (PSL2 × PSL2) | noBad A p.1 p.2.1 p.2.2} =
      {p | badMass A p = 0} := by
    ext p
    exact noBad_iff_badMass_zero hA hne p.1 p.2.1 p.2.2
  rw [he]
  exact measurableSet_eq_fun (measurable_badMass hA hne) measurable_const

/-- A literal test of fibers of the SAME original projection. -/
def parameterFibers (Gamma : SurfaceGroup) (A : Set (unitInterval × unitInterval))
    (a b : PSL2) : Prop :=
  ∀ s t : unitInterval, projectedSegment Gamma a s = projectedSegment Gamma b t → (s, t) ∈ A

/-- No desired topology result is an input: original orbit fibers and the
proved compact collision bound establish the finite test in both directions. -/
theorem parameterFibers_iff_noBad (Gamma : SurfaceGroup)
    (A : Set (unitInterval × unitInterval)) {a b : PSL2} (n : ℕ)
    (ha : rootScreen n a) (hb : rootScreen n b) :
    parameterFibers Gamma A a b ↔ noBad A (actualFullWindow Gamma (2 * n)) a b := by
  constructor
  · intro hf g hg
    rintro ⟨u, hu, he⟩
    have hmem := ((mem_actualFullWindow Gamma (2 * n) g).mp hg).1
    have hp : projectedSegment Gamma a u.1 = projectedSegment Gamma b u.2 :=
      (projection_eq_iff Gamma _ _).mpr ⟨⟨g, hmem⟩, he⟩
    exact hu (hf u.1 u.2 hp)
  · intro hn s t he
    obtain ⟨g, hg⟩ := (projection_eq_iff Gamma _ _).mp he
    have hw := collision_mem_window Gamma n ha hb g.property s t hg
    by_contra hnot
    exact hn g.val hw ⟨(s, t), hnot, hg⟩

end WP.V5.Local.ConformalWitness.BasedLoops

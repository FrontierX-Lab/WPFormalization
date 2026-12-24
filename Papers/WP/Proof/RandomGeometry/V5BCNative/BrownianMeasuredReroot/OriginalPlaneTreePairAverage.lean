import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePairConvergence
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeadLimit
import Batteries.Tactic.OpenPrivate

/-! Joint lifetime and spatial labels sampled from the same ordered input. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped unitInterval Topology BoundedContinuousFunction

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

open private uniform_fst from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaatLaw
open private avg avg_prod avg_bound avg_label integral_avg from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkAverages

private abbrev P := C(I, ℝ)

private instance shape (m : ℕ) : Nonempty (PlaneShape m) :=
  ⟨(uniformPlaneLabelledTree m).support_nonempty.choose.1⟩

def planePair {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) : P × P :=
  (centeredShapePath q.1, planeLabelPath hm (scale m) q)

def planePairLaw (n : ℕ) : ProbabilityMeasure (P × P) :=
  ⟨((uniformPlaneLabelledTree (n + 1)).map (planePair (Nat.succ_pos n))).toMeasure,
    inferInstance⟩

theorem planePairLaw_fst (n : ℕ) :
    (planePairLaw n : Measure (P × P)).fst = (centeredShapeLaw (n + 1) : Measure P) := by
  change (((uniformPlaneLabelledTree (n + 1)).map (planePair (Nat.succ_pos n))).toMeasure.map
      Prod.fst) = (((PMF.uniformOfFintype (PlaneShape (n + 1))).map centeredShapePath).toMeasure)
  rw [PMF.toMeasure_map _ _ continuous_fst.measurable, PMF.map_comp]
  change ((PMF.uniformOfFintype (PlaneShape (n + 1) × (Fin (n + 1) → Fin 3))).map
    (centeredShapePath ∘ Prod.fst)).toMeasure = _
  rw [← PMF.map_comp, uniform_fst]

theorem planePairLaw_snd (n : ℕ) :
    (planePairLaw n : Measure (P × P)).snd =
      (planeLabelPathLaw (scale (n + 1)) n : Measure P) := by
  change (((uniformPlaneLabelledTree (n + 1)).map (planePair (Nat.succ_pos n))).toMeasure.map
      Prod.snd) = _
  rw [PMF.toMeasure_map _ _ continuous_snd.measurable, PMF.map_comp]
  rfl

theorem planePair_tight :
    IsTightMeasureSet (range fun n => (planePairLaw n : Measure (P × P))) := by
  apply IsTightMeasureSet.prodMk
  · have ht := isTightMeasureSet_of_isCompact_closure
      centeredShapeLaw_limit.isCompact_insert_range.closure
    refine ht.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [planePairLaw_fst]
    exact ⟨_, Or.inr (mem_range_self _), rfl⟩
  · refine tight_plane_label_path.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [planePairLaw_snd]
    exact mem_range_self n

variable {k m : ℕ} (s t : Fin k → I) (d c : Fin k → ℝ)

theorem linearTest_norm (x : P) : ‖linearTest s d x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def mixedTest : P →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => linearTest s d x * gaussianTest t c x)
    ((continuous_linearTest s d).mul (gaussianTest t c).continuous) ‖gaussianTest t c‖
    (fun x => by
      rw [norm_mul, linearTest_norm, one_mul]
      exact (gaussianTest t c).norm_coe_le_norm x)

private theorem mixed_avg (hm : 0 < m) (q : PlaneShape m) (hb : markBound c m ≤ 1) :
    ‖avg (fun f => linearTest s d (centeredShapePath q) *
      linearTest t c (planeLabelPath hm (scale m) (q, f))) -
      mixedTest s t d c (centeredShapePath q)‖ ≤ totalBound c m := by
  have he {A : Type} [Fintype A] (a : ℂ) (g : A → ℂ) :
      avg (fun f => a * g f) = a * avg g := by rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]
  rw [he]
  change ‖linearTest s d (centeredShapePath q) * _ -
    linearTest s d (centeredShapePath q) * gaussianTest t c (centeredShapePath q)‖ ≤ _
  rw [← mul_sub, norm_mul, linearTest_norm, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (avg_label t c hm q hb) (markChar_gaussian t c hm q hb))

private theorem integral_avg_pair {A : Type} [Fintype A] [Nonempty A]
    (r : A → P × P) (g : P × P → ℂ) (hg : Continuous g) :
    (∫ x, g x ∂((PMF.uniformOfFintype A).map r).toMeasure) = avg (fun a => g (r a)) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hr := measurable_of_countable r
  rw [← PMF.toMeasure_map _ _ hr, integral_map hr.aemeasurable hg.measurable.aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [avg, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
    div_eq_inv_mul]

theorem mixedTest_error (n : ℕ) (hb : markBound c (n + 1) ≤ 1) :
    ‖(∫ x, linearTest s d x.1 * linearTest t c x.2 ∂(planePairLaw n : Measure (P × P))) -
      ∫ x, mixedTest s t d c x ∂(centeredShapeLaw (n + 1) : Measure P)‖ ≤
      totalBound c (n + 1) := by
  let r := planePair (Nat.succ_pos n)
  let g (x : P × P) := linearTest s d x.1 * linearTest t c x.2
  have hg : Continuous g := ((continuous_linearTest _ _).comp continuous_fst).mul
    ((continuous_linearTest _ _).comp continuous_snd)
  have h : (∫ x, g x ∂(planePairLaw n : Measure (P × P))) = avg (fun a => g (r a)) :=
    integral_avg_pair r g hg
  change ‖(∫ x, g x ∂(planePairLaw n : Measure (P × P))) -
    ∫ x, mixedTest s t d c x ∂((PMF.uniformOfFintype (PlaneShape (n + 1))).map
      centeredShapePath).toMeasure‖ ≤ _
  rw [h, integral_avg _ _ (mixedTest s t d c).continuous, avg_prod]
  exact avg_bound fun q => mixed_avg s t d c (Nat.succ_pos n) q hb

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

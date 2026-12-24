import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.BranchDensity
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod

/-! Actual s-finite component kernels for the Fubini step of the cylinder
identification. These are weighted fixed Lebesgue cells, not probability
assumptions or new tree models. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

def sideDensity (a : ℝ) (s : Shape) (x : WP.V5.BC.Coordinates s) : ℝ≥0∞ := by
  classical
  exact if WP.V5.BC.Admissible a s x then ENNReal.ofReal (xiCrit ^ s.numLeaves / Fcrit a) else 0

theorem measurable_sideDensity (s : Shape) :
    Measurable (fun q : ℝ × WP.V5.BC.Coordinates s => sideDensity q.1 s q.2) := by
  classical
  unfold sideDensity
  exact Measurable.ite (WP.V5.BC.measurableSet_admissible_joint s)
    (measurable_const.div (measurable_Fcrit.comp measurable_fst)).ennreal_ofReal measurable_const

theorem measurable_infinitePrefixDensity_joint (c : WP.V5.BC.PrefixContext Unit) :
    Measurable (fun q : ℝ × WP.V5.BC.Coordinates (c.plug .nil) =>
      WP.V5.BC.infinitePrefixDensity q.1 c q.2) := by
  classical
  unfold WP.V5.BC.infinitePrefixDensity
  exact Measurable.ite (WP.V5.BC.measurableSet_admissible_joint (c.plug .nil))
    (WP.V5.BC.measurable_localSpineProduct_joint c).ennreal_ofReal measurable_const

def sideCellKernel (s : Shape) : Kernel ℝ (WP.V5.BC.Coordinates s) :=
  (Kernel.const ℝ (WP.V5.BC.angleVolume s)).withDensity (fun a x => sideDensity a s x)

instance sideCellKernel_sfinite (s : Shape) : IsSFiniteKernel (sideCellKernel s) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro a x
  unfold sideDensity
  split_ifs <;> simp only [ENNReal.ofReal_ne_top, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]

theorem sideDensity_eq_indicator (a : ℝ) (s : Shape) :
    sideDensity a s = {x | WP.V5.BC.Admissible a s x}.indicator
      (fun _ => sideCellWeight a s) := by
  classical
  funext x
  by_cases hx : WP.V5.BC.Admissible a s x
  · have ha := WP.V5.BC.admissible_type_bounds _ _ _ hx
    have hFa : 0 < Fcrit a := by
      rw [← legacy_F]
      exact WP.V5.BC.criticalF_pos a ⟨ha.1, ha.2.le⟩
    have hξ : 0 < xiCrit := by rw [← legacy_xi]; exact WP.V5.BC.criticalXi_pos
    simp only [sideDensity, ite_eq_left hx, sideCellWeight]
    rw [Set.indicator_of_mem (show x ∈ {x | WP.V5.BC.Admissible a s x} from hx)]
    rw [ENNReal.ofReal_div_of_pos hFa, ENNReal.ofReal_pow hξ.le]
  · simp only [sideDensity, ite_eq_right hx]
    rw [Set.indicator_of_notMem (show x ∉ {x | WP.V5.BC.Admissible a s x} from hx)]

/-- Exact identification with the canonical finite-child cell component,
including invalid incoming types where both restrictions vanish. -/
theorem sideCellKernel_apply (s : Shape) (a : ℝ) :
    sideCellKernel s a = sideCellComponent a s := by
  classical
  rw [sideCellKernel, Kernel.withDensity_apply _ (measurable_sideDensity s), Kernel.const_apply]
  rw [sideDensity_eq_indicator, withDensity_indicator (WP.V5.BC.measurableSet_admissible a s), withDensity_const,
    sideCellComponent, ← legacy_cellMeasure]
  rfl

def prefixComponentKernel (c : WP.V5.BC.PrefixContext Unit) :
    Kernel ℝ (WP.V5.BC.Coordinates (c.plug .nil)) :=
  (Kernel.const ℝ (WP.V5.BC.angleVolume (c.plug .nil))).withDensity
    (fun b x => WP.V5.BC.infinitePrefixDensity b c x)

instance prefixComponentKernel_sfinite (c : WP.V5.BC.PrefixContext Unit) :
    IsSFiniteKernel (prefixComponentKernel c) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro b x
  unfold WP.V5.BC.infinitePrefixDensity
  split_ifs <;> simp only [ENNReal.ofReal_ne_top, ne_eq, ENNReal.zero_ne_top, not_false_eq_true]

theorem prefixComponentKernel_apply (c : WP.V5.BC.PrefixContext Unit) (b : ℝ) :
    prefixComponentKernel c b = WP.V5.BC.infinitePrefixComponent b c := by
  rw [prefixComponentKernel, Kernel.withDensity_apply _ (measurable_infinitePrefixDensity_joint c),
    Kernel.const_apply]
  rfl

def branchCoordinatesKernel (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    Kernel (ℝ × ℝ) (WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.plug .nil)) :=
  (sideCellKernel s).comap Prod.fst measurable_fst ×ₖ
    (prefixComponentKernel c).comap Prod.snd measurable_snd

instance branchCoordinatesKernel_sfinite (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    IsSFiniteKernel (branchCoordinatesKernel s c) := by
  unfold branchCoordinatesKernel
  infer_instance

theorem branchCoordinatesKernel_apply (s : Shape) (c : WP.V5.BC.PrefixContext Unit) (ab : ℝ × ℝ) :
    branchCoordinatesKernel s c ab =
      (sideCellComponent ab.1 s).prod (WP.V5.BC.infinitePrefixComponent ab.2 c) := by
  rw [branchCoordinatesKernel, Kernel.prod_apply]
  simp only [Kernel.comap_apply, sideCellKernel_apply, prefixComponentKernel_apply]

end WP.V5.Brownian.BC.Common.Followup

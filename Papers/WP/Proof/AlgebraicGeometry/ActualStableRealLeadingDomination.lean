import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLogGap

/-! Exponential domination for sums and independent cuffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {l : E → ℝ} {f b : ℝ → E → ℝ}

def Controlled (μ : Measure E) (l : E → ℝ) (f : ℝ → E → ℝ) : Prop :=
  ∃ B : E → ℝ, Integrable B μ ∧
    ∀ r : ℝ, 2 ≤ r → AEStronglyMeasurable (f r) μ ∧
      ∀ᵐ t ∂μ, |f r t| * exp (-l t) ≤ B t

theorem Controlled.congr (hf : Controlled μ l f)
    (h : ∀ r : ℝ, 2 ≤ r → f r =ᵐ[μ] b r) : Controlled μ l b := by
  obtain ⟨B, hB, h'⟩ := hf
  refine ⟨B, hB, fun r hr => ⟨(h' r hr).1.congr (h r hr), ?_⟩⟩
  filter_upwards [(h' r hr).2, h r hr] with z hz he using he ▸ hz

theorem Controlled.add (hf : Controlled μ l f) (hb : Controlled μ l b) :
    Controlled μ l (fun r t => f r t + b r t) := by
  obtain ⟨B, hB, h⟩ := hf
  obtain ⟨C, hC, h'⟩ := hb
  refine ⟨_, hB.add hC, fun r hr => ⟨(h r hr).1.add (h' r hr).1, ?_⟩⟩
  filter_upwards [(h r hr).2, (h' r hr).2] with z hz hz'
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (exp_pos _).le).trans
    ((add_mul _ _ _).le.trans (add_le_add hz hz'))

theorem Controlled.sum {ι : Type} (I : Finset ι) (F : ι → ℝ → E → ℝ)
    (h : ∀ i ∈ I, Controlled μ l (F i)) :
    Controlled μ l (fun r t => ∑ i ∈ I, F i r t) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 0, integrable_zero _ _ _, fun _ _ =>
      ⟨aestronglyMeasurable_const, by simp⟩⟩
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Controlled.term (l p : E → ℝ) (a : ℝ → ℝ)
    (hp : AEStronglyMeasurable p μ)
    (hi : Integrable (fun z => p z * exp (-l z)) μ)
    (C : ℝ) (hc : ∀ r : ℝ, 2 ≤ r → |a r| ≤ C) :
    Controlled μ l (fun r z => a r * p z) := by
  refine ⟨_, hi.abs.const_mul C, fun r hr => ⟨hp.const_mul _, ?_⟩⟩
  filter_upwards with z
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc r hr) (by positivity)

abbrev ray : Measure ℝ := volume.restrict (Set.Ioi 0)
abbrev quadrant : Measure (ℝ × ℝ) := ray.prod ray
def total (z : ℝ × ℝ) := z.1 + z.2

theorem Controlled.product {f b : ℝ → ℝ → ℝ} (hf : Controlled ray id f)
    (hb : Controlled ray id b) :
    Controlled quadrant total (fun r z => f r z.1 * b r z.2) := by
  obtain ⟨B, hB, h⟩ := hf
  obtain ⟨C, hC, h'⟩ := hb
  refine ⟨_, hB.mul_prod hC, fun r hr =>
    ⟨(h r hr).1.comp_fst.mul (h' r hr).1.comp_snd, ?_⟩⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h r hr).2,
    Measure.quasiMeasurePreserving_snd.ae (h' r hr).2] with z hz hz'
  rw [abs_mul, total, neg_add, exp_add, mul_mul_mul_comm]
  exact mul_le_mul hz hz' (by positivity) (le_trans (by positivity) hz)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

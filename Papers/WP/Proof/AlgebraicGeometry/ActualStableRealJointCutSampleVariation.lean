import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleMass

/-! Moving weights and background forms require only fixed-parameter mass bounds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


open Set MeasureTheory
variable {κ X : Type} [Fintype κ] [MeasurableSpace X] {ν : Measure X}

def probe (w : ℕ → X → ℝ) (Ω : ℕ → X → Alt d 2) (H : ℕ → X → κ → Alt d 2)
    (n : ℕ) (x : X) (c : κ → ℝ) : ℝ :=
  w n x * liouville (Ω n x + ∑ i, c i • H n x i)

theorem curvature_l1 {δ : ℕ → κ → ℝ}
    (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (U : ℕ → X → κ → ℝ) (hu : ∀ n, Measurable (U n))
    (hs : ∀ᶠ n in atTop, ∀ x i, U n x i ∈ Icc 0 (δ n i))
    (w : ℕ → X → ℝ) (Ω : ℕ → X → Alt d 2) (H : ℕ → X → κ → Alt d 2)
    {b : ℝ} (hb : 0 < b)
    (hi : ∀ c : κ → ℝ, (∀ i, c i ∈ Icc 0 b) → ∃ B : ℝ, ∀ n,
      Integrable (fun x => probe w Ω H n x c) ν ∧ ∫ x, ‖probe w Ω H n x c‖ ∂ν ≤ B) :
    (∀ᶠ n in atTop, Integrable (fun x => probe w Ω H n x (U n x) - probe w Ω H n x 0) ν) ∧
      Tendsto (fun n => ∫ x, ‖probe w Ω H n x (U n x) - probe w Ω H n x 0‖ ∂ν)
        atTop (𝓝 0) := by
  obtain ⟨J, _, t, r, ht, hr, he⟩ := sample_density κ d hb
  refine sample_mass hδ r hr U hu hs (fun j n x => probe w Ω H n x (t j))
    (fun j => hi _ (ht j)) _ hb ?_
  intro n x h
  have hv (c : κ → ℝ) (hc : ∀ i, c i ∈ Icc 0 b) :
      probe w Ω H n x c = ∑ j, r j c * probe w Ω H n x (t j) := by
    unfold probe
    rw [he _ _ c hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hv _ h, hv 0 (fun _ => ⟨le_rfl, hb.le⟩), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

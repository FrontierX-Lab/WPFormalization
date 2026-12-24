import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesEdge

/-! Apply dominated convergence to the weighted curl after excising a mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

variable {w : ℂ → ℝ} {b : Ω}

local notation "A" n:max => annulus ((n : ℝ) + 1)

theorem bounded_cut (n : ℕ) (z : ℂ) : ‖(A n) z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (annulus_range _ _).1]
  exact (annulus_range _ _).2

theorem cut_int {f : ℂ → ℝ} (hi : Integrable f) (n : ℕ) :
    Integrable (fun z => (A n) z * f z) :=
  hi.bdd_mul (annulus_smooth (a := (n : ℝ) + 1) (by positivity)).continuous.aestronglyMeasurable
    (Eventually.of_forall (bounded_cut n))

theorem cut_limit {f : ℂ → ℝ} (hi : Integrable f) :
    Tendsto (fun n : ℕ => ∫ z, (A n) z * f z) atTop (𝓝 (∫ z, f z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (cut_int hi n).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bounded_cut n z)
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with z hz
  apply tendsto_const_nhds.congr'
  have h : 0 ∉ ({z} : Set ℂ) := fun he => hz (Eq.symm he)
  filter_upwards [annulus_away (isCompact_singleton (x := z)) h] with n ht
  rw [(ht z rfl).self_of_nhds, Pi.one_apply, one_mul]

theorem masked (hw : Test w) (hb : ∀ z ∈ tsupport w, z ≠ 0 → ContDiffAt ℝ ∞ b z)
    (hi : Integrable (fun z => w z * curl b z)) (n : ℕ) :
    Integrable (exterior (A n * w) b) ∧
    (∫ z, (A n) z * (w z * curl b z)) = -∫ z, exterior (A n * w) b z := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have ht : Test (A n * w) :=
    ⟨(annulus_smooth hn).mul hw.smooth, hw.compact.mul_left (f := A n)⟩
  have hs : ∀ z ∈ tsupport (A n * w), ContDiffAt ℝ ∞ b z := by
    intro z hz
    apply hb z
    · by_contra he
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp he] with y hy
      simp [hy]
    intro he
    subst z
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [annulus_zero hn] with y hy
    simp [hy]
  refine ⟨exterior_int ht fun z h => Or.inl (hs z h), ?_⟩
  have hm : Integrable (fun z => (A n * w) z * curl b z) := by
    simpa only [Pi.mul_apply, mul_assoc] using cut_int hi n
  simpa only [Pi.mul_apply, mul_assoc] using compact ht hs hm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

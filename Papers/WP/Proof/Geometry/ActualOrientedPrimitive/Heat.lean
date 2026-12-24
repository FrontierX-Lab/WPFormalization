import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.OrbitalSum
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalExtension

/-! Literal paper orbital summands and their complex heat specialization.
All n : Nat denote the positive repetition n+1, without a finite truncation. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.Geometry.ActualOrientedPrimitive
open HyperbolicModel HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows

variable (Γ : Subgroup SL(2, ℝ)) [hfree : IsCancelSMul Γ ℍ]

/-- The paper's one-orientation summand, for an arbitrary complex test. -/
def orientedRepetition (H : ℝ → ℂ) (u : Primitive Γ) (n : ℕ) : ℂ :=
  let ell := length Γ u
  let v := ((n : ℝ) + 1) * ell
  (ell : ℂ) / (2 * (Real.sinh (v / 2) : ℂ)) * H v

/-- The existing unoriented convention, including both orientations. -/
def unorientedRepetition (H : ℝ → ℂ) (u : Classes.Primitive Γ) (n : ℕ) : ℂ :=
  let ell := Classes.length Γ u
  let v := ((n : ℝ) + 1) * ell
  (ell : ℂ) / (Real.sinh (v / 2) : ℂ) * H v

omit hfree in
lemma orientedRepetition_eq_half (H : ℝ → ℂ) (u : Primitive Γ) (n : ℕ) :
    orientedRepetition Γ H u n = unorientedRepetition Γ H (forget Γ u) n / 2 := by
  dsimp [orientedRepetition, unorientedRepetition, length]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The arbitrary complex orbital series is absolutely summable in the
oriented convention whenever the existing unoriented series is. -/
theorem oriented_repetitions_summable (H : ℝ → ℂ)
    (h : Summable (fun p : Classes.Primitive Γ × ℕ => ‖unorientedRepetition Γ H p.1 p.2‖)) :
    Summable (fun p : Primitive Γ × ℕ => ‖orientedRepetition Γ H p.1 p.2‖) := by
  simpa only [orientedRepetition_eq_half] using
    summable_half_forget Γ (fun p => unorientedRepetition Γ H p.1 p.2) h

/-- Full equality for all primitive classes and every positive repetition. -/
theorem oriented_orbital_eq_unoriented (H : ℝ → ℂ)
    (h : Summable (fun p : Classes.Primitive Γ × ℕ => ‖unorientedRepetition Γ H p.1 p.2‖)) :
    (∑' p : Primitive Γ × ℕ, orientedRepetition Γ H p.1 p.2) =
      ∑' p : Classes.Primitive Γ × ℕ, unorientedRepetition Γ H p.1 p.2 := by
  simpa only [orientedRepetition_eq_half] using
    tsum_half_forget_eq Γ (fun p => unorientedRepetition Γ H p.1 p.2) h

/-- Equality holds for the absolute sums as well. -/
theorem oriented_orbital_norm_eq_unoriented (H : ℝ → ℂ)
    (h : Summable (fun p : Classes.Primitive Γ × ℕ => ‖unorientedRepetition Γ H p.1 p.2‖)) :
    (∑' p : Primitive Γ × ℕ, ‖orientedRepetition Γ H p.1 p.2‖) =
      ∑' p : Classes.Primitive Γ × ℕ, ‖unorientedRepetition Γ H p.1 p.2‖ := by
  simpa only [orientedRepetition_eq_half] using
    tsum_norm_half_forget_eq Γ (fun p => unorientedRepetition Γ H p.1 p.2) h

/-- Absolute convergence legitimizes the source primitive-then-repetition order. -/
theorem oriented_orbital_eq_iterated (H : ℝ → ℂ)
    (h : Summable (fun p : Classes.Primitive Γ × ℕ => ‖unorientedRepetition Γ H p.1 p.2‖)) :
    (∑' p : Primitive Γ × ℕ, orientedRepetition Γ H p.1 p.2) =
      ∑' u : Classes.Primitive Γ, ∑' n : ℕ, unorientedRepetition Γ H u n := by
  rw [oriented_orbital_eq_unoriented Γ H h]
  exact h.of_norm.tsum_prod

omit hfree in
lemma unoriented_heat_repetition (chi : ℝ → ℝ) (z : ℂ) (u : Classes.Primitive Γ) (n : ℕ) :
    unorientedRepetition Γ (fun v => ((1 - chi v : ℝ) : ℂ) * geodesicHeatKernel z v) u n =
      cutoffHeatRepetition (Classes.length Γ u) chi z n := by
  dsimp [unorientedRepetition, cutoffHeatRepetition]
  push_cast
  ring

/-- Every existing summable heat tail has the literal oriented interpretation. -/
theorem oriented_heat_tail (chi : ℝ → ℝ) (z : ℂ)
    (h : Summable (fun p : Classes.Primitive Γ × ℕ =>
      cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2)) :
    Summable (fun p : Primitive Γ × ℕ =>
      ‖orientedRepetition Γ (fun v => ((1 - chi v : ℝ) : ℂ) * geodesicHeatKernel z v)
        p.1 p.2‖) ∧
    (∑' p : Primitive Γ × ℕ,
      orientedRepetition Γ (fun v => ((1 - chi v : ℝ) : ℂ) * geodesicHeatKernel z v)
        p.1 p.2) = actualHeatOrbitalTail Γ chi z ∧
    (∑' p : Primitive Γ × ℕ,
      ‖orientedRepetition Γ (fun v => ((1 - chi v : ℝ) : ℂ) * geodesicHeatKernel z v)
        p.1 p.2‖) =
      ∑' p : Classes.Primitive Γ × ℕ,
        ‖cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2‖ := by
  have habs : Summable (fun p : Classes.Primitive Γ × ℕ =>
      ‖unorientedRepetition Γ
        (fun v => ((1 - chi v : ℝ) : ℂ) * geodesicHeatKernel z v) p.1 p.2‖) := by
    simpa only [unoriented_heat_repetition] using h.norm
  refine ⟨oriented_repetitions_summable Γ _ habs, ?_, ?_⟩
  · simpa only [unoriented_heat_repetition, actualHeatOrbitalTail] using
      oriented_orbital_eq_unoriented Γ _ habs
  · simpa only [unoriented_heat_repetition] using
      oriented_orbital_norm_eq_unoriented Γ _ habs

/-- The full complex heat kernel, for every Re(z)>0, needs no extra
summability hypothesis: the existing actual tail and finite catalogue prove it. -/
theorem full_oriented_heat (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ]
    [hfree : IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ Set.univ ≠ ⊤)
    (z : ℂ) (hz : 0 < z.re) :
    Summable (fun p : Primitive Γ × ℕ =>
      ‖orientedRepetition Γ (geodesicHeatKernel z) p.1 p.2‖) ∧
    (∑' p : Primitive Γ × ℕ, orientedRepetition Γ (geodesicHeatKernel z) p.1 p.2) =
      actualHeatOrbitalTail Γ (fun _ => 0) z ∧
    (∑' p : Primitive Γ × ℕ, ‖orientedRepetition Γ (geodesicHeatKernel z) p.1 p.2‖) =
      ∑' p : Classes.Primitive Γ × ℕ,
        ‖cutoffHeatRepetition (Classes.length Γ p.1) (fun _ => 0) z p.2‖ := by
  have h := WP.V5.Stage1.RegularizedHeat.full_orbital_heat_summable Γ hf z hz
  simpa only [sub_zero, Complex.ofReal_one, one_mul] using
    oriented_heat_tail Γ (fun _ => 0) z h

/-- The full oriented heat has the literal primitive-then-all-repetitions order. -/
theorem full_oriented_heat_eq_iterated (Γ : Subgroup SL(2, ℝ))
    [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ Set.univ ≠ ⊤) (z : ℂ) (hz : 0 < z.re) :
    actualHeatOrbitalTail Γ (fun _ => 0) z =
      ∑' u : Primitive Γ, ∑' n : ℕ, orientedRepetition Γ (geodesicHeatKernel z) u n := by
  have h := full_oriented_heat Γ hf z hz
  exact h.2.1.symm.trans h.1.of_norm.tsum_prod

/-- The two legitimate iterated orders agree with the existing canonical
unoriented heat series; the canonical iterated-series theorem is reused. -/
theorem full_oriented_existing_iterated (Γ : Subgroup SL(2, ℝ))
    [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ Set.univ ≠ ⊤) (z : ℂ) (hz : 0 < z.re) :
    (∑' u : Primitive Γ, ∑' n : ℕ, orientedRepetition Γ (geodesicHeatKernel z) u n) =
      ∑' u : Classes.Primitive Γ, ∑' n : ℕ,
        cutoffHeatRepetition (Classes.length Γ u) (fun _ => 0) z n := by
  rw [← full_oriented_heat_eq_iterated Γ hf z hz]
  exact actualHeatOrbitalTail_eq_iterated Γ (fun _ => 0) z
    (WP.V5.Stage1.RegularizedHeat.full_orbital_heat_summable Γ hf z hz)

end WP.Geometry.ActualOrientedPrimitive

import Papers.WP.Proof.Local.GenuineCutModuli.ActualMeasuredCutSubgroupUnfolding
import Mathlib.GroupTheory.GroupAction.Quotient

/-! A marked identity integrates as a sum over genuine geometric
marking orbits. Each integral uses a single marked object and the
stabilizer weight from the original local quotient charts. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.BoundaryRelabelProposal

open Set MeasureTheory Function
open scoped ENNReal

variable {K I : Type*} [Group K] [MulAction K I]

local notation "Orbs" => MulAction.orbitRel.Quotient K I
local notation "Stab" => MulAction.stabilizer K

theorem markedClass_tsum (K : Type*) [Group K] [MulAction K I] (F : I → ℝ≥0∞) :
    (∑' i, F i) = ∑' o : MulAction.orbitRel.Quotient K I,
      ∑' c : K ⧸ MulAction.stabilizer K o.out, F (c.out • o.out) := by
  let e := MulAction.selfEquivSigmaOrbits K I
  rw [← e.symm.tsum_eq F, ENNReal.tsum_sigma']
  refine tsum_congr fun o => ?_
  let E := MulAction.orbitEquivQuotientStabilizer K o.out
  change (∑' i : MulAction.orbit K o.out, F i.val) = _
  rw [← E.symm.tsum_eq (fun i : MulAction.orbit K o.out => F i.val)]
  refine tsum_congr fun c => congrArg F ?_
  have he : ((E.symm c : MulAction.orbit K o.out) : I) = c.out • o.out :=
    (congrArg (fun t : K ⧸ MulAction.stabilizer K o.out => (E.symm t : I))
      (Quotient.out_eq c).symm).trans
      (MulAction.orbitEquivQuotientStabilizer_symm_apply K o.out c.out)
  exact he

variable {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q] [MulAction K X]
  [Countable K] [Countable I]

/-- For nonnegative observables and countable index actions, no
finiteness of the set of orbits is needed in the interchange. -/
theorem measuredArcOrbitDisintegration
    (μ : Measure X) (ν : Measure Q) (π : X → Q) (σ : Q → X)
    (hπ : Measurable π) (hσ : Measurable σ) (hr : RightInverse σ π)
    (ho : ∀ x y, π x = π y ↔ ∃ k : K, k • x = y)
    (hp : ∀ k : K, MeasurePreserving (fun x : X => k • x) μ μ)
    (C : MeasuredOrbitCharts K μ π ν) (F : I → X → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) (he : ∀ (k : K) i x, F (k • i) x = F i (k⁻¹ • x))
    (hs : ∀ x, (∑' i, F i x) = 1) :
    ∃ w : (Orbs) → X → ℝ≥0∞, (∀ o, Measurable (w o)) ∧
      (∀ o x, (∑' h : (Stab) o.out, w o (h • x)) = 1) ∧
      ν univ = ∑' o : (Orbs), ∫⁻ x, F o.out x * w o x ∂μ := by
  classical
  choose w hw hsum hint using fun o : (Orbs) => measuredOrbitCharts_exists_subgroup_weight
    μ ν π σ hπ hσ hr ho hp C ((Stab) o.out)
  refine ⟨w, hw, hsum, ?_⟩
  let A (o : (Orbs)) (q : Q) :=
    ∑' c : K ⧸ (Stab) o.out, F o.out (c.out⁻¹ • σ q)
  have hA (o : (Orbs)) : Measurable (A o) := by
    let _ : Countable (K ⧸ (Stab) o.out) :=
      (QuotientGroup.mk_surjective (s := (Stab) o.out)).countable
    exact Measurable.tsum fun c : K ⧸ (Stab) o.out =>
      (hF o.out).comp ((hp _).measurable.comp hσ)
  have h₁ (q : Q) : (∑' o, A o q) = 1 := by
    calc
      (∑' o, A o q) = ∑' o : (Orbs), ∑' c : K ⧸ (Stab) o.out, F (c.out • o.out) (σ q) :=
        tsum_congr fun o => tsum_congr fun c => (he c.out o.out (σ q)).symm
      _ = ∑' i, F i (σ q) := (markedClass_tsum K (fun i : I => F i (σ q))).symm
      _ = 1 := hs (σ q)
  have hi (o : (Orbs)) (h : (Stab) o.out) (x : X) : F o.out (h • x) = F o.out x := by
    have hh := he (h.val)⁻¹ o.out x
    have hfix : (h.val)⁻¹ • o.out = o.out :=
      MulAction.mem_stabilizer_iff.mp ((Stab) o.out |>.inv_mem h.property)
    rw [inv_inv, hfix] at hh
    exact hh.symm
  calc
    ν univ = ∫⁻ q, ∑' o, A o q ∂ν := by simp_rw [h₁]; simp
    _ = ∑' o, ∫⁻ q, A o q ∂ν := lintegral_tsum fun o => (hA o).aemeasurable
    _ = _ := tsum_congr fun o => hint o (F o.out) (hF o.out) (hi o)

end WP.V5.BoundaryRelabelProposal

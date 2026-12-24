import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualCapTrialMass
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CenteredTrialMinmax
import Papers.WP.Proof.Geometry.ActualWeakGradient.SeparatedTrialEnergy
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries

/-! Appendix P.2 on the original finite-area operator: extend each cap
cutoff by zero, assemble the true weak energy, and use all selected
disjoint cap directions in the centered min–max. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory Finset
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace Topology

namespace WP.V5.DenseGeometry
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.DenseSpectral WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem capTrial_support_subset {X : Type*} [TopologicalSpace X]
    {S W : Set X} (hS : IsOpen S) (hW : IsOpen W) (hFront : frontier S ⊆ W)
    {φ : X → ℝ} (hCollar : ∀ x ∈ S ∩ W, φ x = 1) : tsupport (capTrial S φ) ⊆ S := by
  have hs : Function.support (capTrial S φ) ⊆ closure S ∩ Wᶜ := by
    intro x hx
    have hxS : x ∈ S := by
      by_contra h
      exact hx (by simp [capTrial,capTrialValue,indicator_of_notMem h])
    refine ⟨subset_closure hxS,?_⟩
    intro hxW
    exact hx (by simp [capTrial,capTrialValue,indicator_of_mem hxS,hCollar x ⟨hxS,hxW⟩])
  have hc := closure_minimal hs (isClosed_closure.inter hW.isClosed_compl)
  intro x hx
  have h := hc hx
  by_contra hxS
  exact h.2 (hFront ⟨h.1,by rwa [hS.interior_eq]⟩)

private theorem memLp_trial_sum {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (u : ι → X → ℂ) (hU : ∀ i, MemLp (u i) 2 μ) (a : ι → ℂ) :
    ∃ h : MemLp (fun x => ∑ i ∈ s, a i * u i x) 2 μ,
      h.toLp _ = ∑ i ∈ s, a i • (hU i).toLp (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨MemLp.zero,MemLp.toLp_zero _⟩
  | insert j s hj hs =>
    obtain ⟨hS,hS'⟩ := hs
    simp only [sum_insert hj]
    have hm := (hU j).const_smul (a j)
    refine ⟨hm.add hS,?_⟩
    change (hm.add hS).toLp ((a j • u j) + fun x => ∑ i ∈ s, a i * u i x) = _
    rw [MemLp.toLp_add hm hS,MemLp.toLp_const_smul,hS']

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

private theorem actual_centered_cap_combination {k : ℕ}
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (u : Fin k → ActualPDE.Surface Γ → ℂ)
    (hU : ∀ i, MemLp (u i) 2 (ActualPDE.surfaceArea Γ))
    (gx gy : Fin k → Plane → ℂ)
    (hDeriv : ∀ i, IsWeakGradient Γ (u i) (gx i) (gy i))
    (hDis : Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))))
    (E : Fin k → ℝ) (hE0 : ∀ i, 0 ≤ E i)
    (hE : ∀ i, gradientEnergy Γ (gx i) (gy i) ≤ ENNReal.ofReal (E i))
    (a : Fin k → ℂ) :
    ActualDualEnergy.energy Γ hG (centerCapTrial (oneL2 Γ) (∑ i, a i • (hU i).toLp (u i))) ≤
      ENNReal.ofReal (∑ i, ‖a i‖^2 * E i) := by
  let v := ∑ i, a i • (hU i).toLp (u i)
  let c := inner ℂ (oneL2 Γ) v / Complex.ofReal (‖oneL2 Γ‖^2)
  let f : ActualPDE.Surface Γ → ℂ :=
    (fun x => ∑ i, a i * u i x) - c • (fun _ => (1:ℂ))
  obtain ⟨hV,hV'⟩ := memLp_trial_sum univ u hU a
  have hOne : MemLp (fun _ : ActualPDE.Surface Γ => (1:ℂ)) 2 (ActualPDE.surfaceArea Γ) := memLp_const _
  have hF : MemLp f 2 (ActualPDE.surfaceArea Γ) := hV.sub (hOne.const_smul c)
  have hFt : hF.toLp f = centerCapTrial (oneL2 Γ) v := by
    rw [centerCapTrial_apply]
    change (hV.sub (hOne.const_smul c)).toLp
      ((fun x => ∑ i, a i * u i x) - c • (fun _ => (1:ℂ))) = v-c • oneL2 Γ
    rw [MemLp.toLp_sub hV (hOne.const_smul c),MemLp.toLp_const_smul,hV']
    rfl
  change ActualDualEnergy.energy Γ hG (centerCapTrial (oneL2 Γ) v) ≤ _
  rw [←hFt,ApprovedClassical.actual_form_dictionary Γ hG]
  have he : f = fun x => (∑ i, a i * u i x)-c := by
    ext x
    simp [f]
  rw [he]
  apply (actual_weak_energy_centered_disjoint_sum Γ u gx gy hDeriv hDis a c).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hE0 i))]
  apply Finset.sum_le_sum
  intro i _
  rw [ENNReal.ofReal_mul (sq_nonneg ‖a i‖)]
  gcongr
  exact hE i

/-- The deterministic good-cap implication from Appendix P.2 (pp.
207–208). Each cap uses its local weak derivative and exact actual
area. Boundary-neighborhood vanishing suffices for a zero extension
on the original surface. The conclusion counts k actual positive
eigenvalues with no dimension loss when centering. -/
theorem actual_good_disjoint_caps_count {k : ℕ}
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (S W : Fin k → Set (ActualPDE.Surface Γ))
    (hS : ∀ i, IsOpen (S i)) (hW : ∀ i, IsOpen (W i))
    (hFront : ∀ i, frontier (S i) ⊆ W i)
    (hDis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (φ : Fin k → ActualPDE.Surface Γ → ℝ) (hφ : ∀ i, Measurable (φ i))
    (hφ1 : ∀ i x, x ∈ S i ∩ W i → φ i x = 1)
    (hR : ∀ i x, x ∈ S i → 0 ≤ φ i x ∧ φ i x ≤ 1)
    (gx gy : Fin k → Plane → ℂ)
    (hDeriv : ∀ i, WeakGradientOn (capPlaneDomain Γ (S i))
      (planeLift Γ (capTrial (S i) (φ i))) (gx i) (gy i))
    (A E : Fin k → ℝ) (η t : ℝ)
    (hB : ∀ i, 0 < (ActualPDE.surfaceArea Γ).real (S i))
    (hη : 0 < η) (ht : 0 < t) (ht4 : t < 1/4)
    (hA : ∀ i, (ActualPDE.surfaceArea Γ).real (S i ∩ Function.support (φ i)) ≤ A i)
    (hSmall : ∀ i, η * (ActualPDE.surfaceArea Γ).real (S i) ≤
      (ActualPDE.surfaceArea Γ).real (S i) - A i -
      ((∑ j, (ActualPDE.surfaceArea Γ).real (S j)) / (ActualPDE.surfaceArea Γ).real univ) *
      (ActualPDE.surfaceArea Γ).real (S i))
    (hE0 : ∀ i, 0 ≤ E i)
    (hE : ∀ i, capWeakEnergy Γ (S i) (gx i) (gy i) ≤ ENNReal.ofReal (E i))
    (hTrial : ∀ i, E i ≤ t * (η * (ActualPDE.surfaceArea Γ).real (S i))) :
    (k : ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Γ hG) (Ioc 0 t) := by
  classical
  let u i := capTrial (S i) (φ i)
  let B i := (ActualPDE.surfaceArea Γ).real (S i)
  have hU (i : Fin k) : MemLp (u i) 2 (ActualPDE.surfaceArea Γ) :=
    capTrial_memLp (hS i).measurableSet (hφ i) (hR i)
  have hSupp (i : Fin k) : tsupport (u i) ⊆ S i :=
    capTrial_support_subset (hS i) (hW i) (hFront i) (hφ1 i)
  have hDis' : Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))) :=
    fun i j hij => (hDis hij).mono (hSupp i) (hSupp j)
  choose Gx Gy hWeak hEnergy using fun i => actual_cap_weak_gradient_zero_extension Γ
    (hS i) (hSupp i) (hDeriv i)
  have hOne : MemLp (fun _ : ActualPDE.Surface Γ => (1:ℂ)) 2 (ActualPDE.surfaceArea Γ) := memLp_const _
  have hMass (i : Fin k) := capTrial_norm_mass (hS i).measurableSet (hφ i) (hR i) (hU i) hOne
  apply actual_centered_disjoint_trial_count Γ hG hnc
    (WP.V5.Spectral.OriginalRayleigh.source_oneL2_ne_zero Γ)
    (fun i => (hU i).toLp (u i)) B A E η t hB hη ht ht4
  · intro i j hij
    exact WP.V5.Stage1.FixedEnergy.inner_toLp_eq_zero_of_disjoint _ _ (hU i) (hU j) (hDis' hij)
  · exact fun i => (sub_le_sub_left (hA i) _).trans (hMass i).1
  · exact fun i => (hMass i).2
  · rw [actual_oneL2_sq_eq_area Γ]
    exact hSmall
  · exact hTrial
  · exact actual_centered_cap_combination Γ hG u hU Gx Gy hWeak hDis' E hE0
      (fun i => (hEnergy i).trans_le (hE i))

end WP.V5.DenseGeometry

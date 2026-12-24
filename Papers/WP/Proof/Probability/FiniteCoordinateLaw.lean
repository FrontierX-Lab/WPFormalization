import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Bases
import Papers.WP.Proof.Probability.PointMeasureDefinitions

noncomputable section
universe u v w

namespace WP.Probability

open Set MeasureTheory Filter TopologicalSpace
open scoped _root_.Topology

/-- Finite-coordinate cylinder events; the set of permitted coordinate vectors
is arbitrary because finite powers of `ℕ` are discrete. -/
def finiteCoordinateCylinders {X : Type u} {I : Type v} (q : X → I → ℕ) : Set (Set X) :=
  {s | ∃ (d : ℕ) (b : Fin d → I) (A : Set (Fin d → ℕ)),
    s = (fun x i => q x (b i)) ⁻¹' A}

theorem finiteCoordinateCylinders_isPiSystem {X : Type u} {I : Type v}
    (q : X → I → ℕ) : IsPiSystem (finiteCoordinateCylinders q) := by
  rintro s ⟨d, b, A, rfl⟩ t ⟨e, c, B, rfl⟩ _
  refine ⟨d + e, Fin.addCases b c,
    {z | (fun i => z (Fin.castAdd e i)) ∈ A ∧ (fun i => z (Fin.natAdd d i)) ∈ B}, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Fin.addCases_left, Fin.addCases_right]

theorem finiteCoordinateCylinders_isOpen {X : Type u} [TopologicalSpace X]
    {I : Type v} {q : X → I → ℕ} (hq : Continuous q)
    {s : Set X} (hs : s ∈ finiteCoordinateCylinders q) : IsOpen s := by
  obtain ⟨d, b, A, rfl⟩ := hs
  exact (isOpen_discrete A).preimage (continuous_pi (fun i => (continuous_apply (b i)).comp hq))

theorem finiteCoordinateCylinders_nhds {X : Type u} [TopologicalSpace X]
    {I : Type v} {q : X → I → ℕ} (hq : _root_.Topology.IsInducing q)
    (u : Set X) (hu : IsOpen u) (x : X) (hx : x ∈ u) :
    ∃ s ∈ finiteCoordinateCylinders q, s ∈ 𝓝 x ∧ s ⊆ u := by
  classical
  obtain ⟨s, hs, hxs, hsu⟩ :=
    (hq.isTopologicalBasis (isTopologicalBasis_pi (fun _ : I => isTopologicalBasis_opens))).exists_subset_of_mem_open hx hu
  obtain ⟨t, ⟨U, F, _, rfl⟩, rfl⟩ := hs
  let e : Fin F.card ≃ F := (Finset.equivFin F).symm
  let b : Fin F.card → I := fun i => (e i).val
  let A : Set (Fin F.card → ℕ) := {fun i => q x (b i)}
  let s : Set X := (fun y i => q y (b i)) ⁻¹' A
  have hs : s ∈ finiteCoordinateCylinders q := ⟨F.card, b, A, rfl⟩
  refine ⟨s, hs, (finiteCoordinateCylinders_isOpen hq.continuous hs).mem_nhds rfl, ?_⟩
  intro y hy
  apply hsu
  intro j hj
  have heq := congrFun hy (e.symm ⟨j, hj⟩)
  have hyj : q y j = q x j := by simpa only [b, Equiv.apply_symm_apply] using heq
  rw [hyj]
  exact hxs j hj

/-- Weak convergence on a second-countable initial topology follows from weak
convergence of every finite coordinate vector. -/
theorem probabilityMeasure_tendsto_of_finite_coordinates
    {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {I : Type v} {q : X → I → ℕ} (hq : _root_.Topology.IsInducing q)
    {J : Type w} {L : Filter J} [L.IsCountablyGenerated]
    {μ : J → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : ∀ (d : ℕ) (b : Fin d → I),
      Tendsto (fun j => (μ j).map (fun x i => q x (b i))) L
        (𝓝 (ν.map (fun x i => q x (b i))))) :
    Tendsto μ L (𝓝 ν) := by
  apply (finiteCoordinateCylinders_isPiSystem q).tendsto_probabilityMeasure_of_tendsto_of_mem
    (fun s hs => (finiteCoordinateCylinders_isOpen hq.continuous hs).measurableSet)
    (finiteCoordinateCylinders_nhds hq)
  rintro s ⟨d, b, A, rfl⟩
  have hf : Measurable (fun x i => q x (b i)) :=
    (continuous_pi (fun i => (continuous_apply (b i)).comp hq.continuous)).measurable
  have hlim := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (h d b) ⟨isClosed_discrete A, isOpen_discrete A⟩
  simpa only [ProbabilityMeasure.map_apply _ hf.aemeasurable (isOpen_discrete A).measurableSet] using hlim

/-- A version for random variables on varying source probability spaces. -/
theorem lawConverges_of_finite_coordinates
    {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {I : Type v} {q : X → I → ℕ} (hq : _root_.Topology.IsInducing q)
    {Ω : ℕ → Type w} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Ξ : (n : ℕ) → Ω n → X) (hΞ : ∀ n, AEMeasurable (Ξ n) (μ n))
    (Q : ProbabilityMeasure X)
    (hcounts : ∀ (d : ℕ) (b : Fin d → I),
      LawConverges μ (fun n ω i => q (Ξ n ω) (b i)) Q (fun x i => q x (b i))) :
    LawConverges μ Ξ Q id := by
  let P (n : ℕ) : ProbabilityMeasure X := ⟨(μ n).map (Ξ n), inferInstance⟩
  have hP : Tendsto P atTop (𝓝 Q) := by
    apply probabilityMeasure_tendsto_of_finite_coordinates hq
    intro d b
    have hf : Measurable (fun x i => q x (b i)) :=
      (continuous_pi (fun i => (continuous_apply (b i)).comp hq.continuous)).measurable
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have heq (n : ℕ) : (∫ z, f z ∂((P n).map (fun x i => q x (b i)) : Measure (Fin d → ℕ))) =
        ∫ ω, f (fun i => q (Ξ n ω) (b i)) ∂μ n := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
      exact integral_map (hΞ n) (f.continuous.measurable.comp hf).aestronglyMeasurable
    simp_rw [heq]
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hf.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact hcounts d b f
  intro f
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP f
  have heq (n : ℕ) : (∫ z, f z ∂(P n : Measure X)) = ∫ ω, f (Ξ n ω) ∂μ n :=
    integral_map (hΞ n) f.continuous.measurable.aestronglyMeasurable
  simpa only [heq, id_eq] using h

/-- Finite initial exceptions to probability and measurability are harmless. -/
theorem lawConverges_of_eventually_finite_coordinates
    {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {I : Type v} {q : X → I → ℕ} (hq : _root_.Topology.IsInducing q)
    {Ω : ℕ → Type w} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (Ξ : (n : ℕ) → Ω n → X)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hΞ : ∀ᶠ n in atTop, AEMeasurable (Ξ n) (μ n))
    (Q : ProbabilityMeasure X)
    (hcounts : ∀ (d : ℕ) (b : Fin d → I),
      LawConverges μ (fun n ω i => q (Ξ n ω) (b i)) Q (fun x i => q x (b i))) :
    LawConverges μ Ξ Q id := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hμ.and hΞ)
  let μtail : (n : ℕ) → Measure (Ω (n + N)) := fun n => μ (n + N)
  let Xtail : (n : ℕ) → Ω (n + N) → X := fun n => Ξ (n + N)
  let (n : ℕ) : IsProbabilityMeasure (μtail n) := (hN (n + N) (Nat.le_add_left N n)).1
  have hXtail (n : ℕ) : AEMeasurable (Xtail n) (μtail n) :=
    (hN (n + N) (Nat.le_add_left N n)).2
  have htail := lawConverges_of_finite_coordinates hq μtail Xtail hXtail Q
    (fun d b f => (tendsto_add_atTop_iff_nat N).mpr (hcounts d b f))
  exact fun f => (tendsto_add_atTop_iff_nat N).mp (htail f)

end WP.Probability

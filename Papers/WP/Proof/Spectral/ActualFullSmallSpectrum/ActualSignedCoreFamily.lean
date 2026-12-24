import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.ActualSignCoreDomains
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.SignedCoreStrata

/-! A continuous family of real original modes supplies the actual finite
signed core unions and the antipodal dimension bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Stage1
open WP.V5.Local.ConformalWitness.AnchoredHull WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "μ" => OrbitSurface.area l.group
local notation "Q" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group

private abbrev paramSphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private theorem actual_hull_frontier_zero
    (hf : μ univ ≠ ⊤) (i : ActualSignCoreDomain Γ l) : μ (frontier (i.hull Γ l)) = 0 := by
  obtain ⟨hReg, hInt, n, hPos, hArea⟩ := actual_original_hull_regular_euler_area Γ l hf
    i.region i.base i.base_mem i.region_open i.region_connected i.closure_compact
    i.frontier_smooth i.monodromy_noncyclic
  change closure (interior (i.hull Γ l)) = i.hull Γ l at hReg
  change μ (interior (i.hull Γ l)) = μ (i.hull Γ l) at hInt
  have hCl : IsClosed (i.hull Γ l) := hReg ▸ isClosed_closure
  rw [frontier, hCl.closure_eq, measure_sdiff interior_subset isOpen_interior.measurableSet.nullMeasurableSet]
  · rw [hInt, tsub_self]
  · exact ne_top_of_le_ne_top hf (measure_mono (subset_univ _))

private theorem actual_finite_signed_unions_interiors_disjoint
    (hf : μ univ ≠ ⊤) {f : Q → ℝ}
    (P : Finset (PositiveCoreDomain Γ l f)) (M : Finset (PositiveCoreDomain Γ l (fun z => -f z))) :
    Disjoint (interior (⋃ i ∈ P, i.val.hull Γ l)) (interior (⋃ j ∈ M, j.val.hull Γ l)) := by
  let : Measure.IsOpenPosMeasure (OrbitSurface.area l.group) := WP.V5.Task2.CriticalMoving.ActualOperator.actual_surfaceArea_isOpenPosMeasure l.group
  let O := interior (⋃ i ∈ P, i.val.hull Γ l) ∩ interior (⋃ j ∈ M, j.val.hull Γ l)
  let Z₁ := ⋃ i ∈ P, frontier (i.val.hull Γ l)
  let Z₂ := ⋃ j ∈ M, frontier (j.val.hull Γ l)
  have hZ₁ : μ Z₁ = 0 := (measure_biUnion_null_iff P.finite_toSet.countable).mpr fun i _ =>
    actual_hull_frontier_zero Γ l hf i.val
  have hZ₂ : μ Z₂ = 0 := (measure_biUnion_null_iff M.finite_toSet.countable).mpr fun j _ =>
    actual_hull_frontier_zero Γ l hf j.val
  have hSub : O ⊆ Z₁ ∪ Z₂ := by
    intro p hp
    obtain ⟨i,hi,hip⟩ := mem_iUnion₂.mp (interior_subset hp.1)
    obtain ⟨j,hj,hjp⟩ := mem_iUnion₂.mp (interior_subset hp.2)
    by_cases hI : p ∈ frontier (i.val.hull Γ l)
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,hi,hI⟩)
    by_cases hJ : p ∈ frontier (j.val.hull Γ l)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hJ⟩)
    have hiI : p ∈ interior (i.val.hull Γ l) :=
      (closure_sdiff_frontier (i.val.hull Γ l)) ▸ (show p ∈ closure (i.val.hull Γ l) \ frontier (i.val.hull Γ l) from
        ⟨subset_closure hip,hI⟩)
    have hjI : p ∈ interior (j.val.hull Γ l) :=
      (closure_sdiff_frontier (j.val.hull Γ l)) ▸ (show p ∈ closure (j.val.hull Γ l) \ frontier (j.val.hull Γ l) from
        ⟨subset_closure hjp,hJ⟩)
    have hd : Disjoint i.val.region j.val.region := Set.disjoint_left.mpr fun z hp hm =>
      (not_lt_of_ge (i.property z (subset_closure hp)).le) (neg_pos.mp (j.property z (subset_closure hm)))
    exact (Set.disjoint_left.mp
      (actual_projected_original_hull_interiors_disjoint Γ l i.val.region_open j.val.region_open hd
        i.val.base j.val.base i.val.base_mem j.val.base_mem i.val.region_connected j.val.region_connected
        i.val.closure_compact j.val.closure_compact i.val.frontier_smooth j.val.frontier_smooth
        i.val.monodromy_noncyclic j.val.monodromy_noncyclic) hiI hjI).elim
  have hOpen : IsOpen O := isOpen_interior.inter isOpen_interior
  rw [disjoint_iff_inter_eq_empty]
  exact (hOpen.measure_eq_zero_iff μ).mp (measure_mono_null hSub (measure_union_null hZ₁ hZ₂))

private theorem actual_positive_core_union_properties
    {N : ℕ} (hTotal : μ univ = ENNReal.ofReal (2 * Real.pi * (N : ℝ)))
    (f : Q → ℝ) (hCont : Continuous f)
    (hSmooth : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift l.group f) (z : ℂ)) :
    let P := ⋃ i : PositiveCoreDomain Γ l f, i.val.hull Γ l
    ∃ I : Finset (PositiveCoreDomain Γ l f), (⋃ i ∈ I, i.val.hull Γ l) = P ∧
      closure (interior P) = P ∧ μ (interior P) = μ P ∧
      ∃ p : ℕ, μ P = ENNReal.ofReal (2 * Real.pi * (p : ℝ)) ∧
        (Nonempty (PositiveCoreDomain Γ l f) → 0 < p) := by
  intro P
  let I := PositiveCoreDomain Γ l f
  let Y (i : I) := i.val.hull Γ l
  let label (i : I) := connectedComponentIn {z | 0 < f z} (π i.val.base)
  let : Measure.IsOpenPosMeasure (OrbitSurface.area l.group) := WP.V5.Task2.CriticalMoving.ActualOperator.actual_surfaceArea_isOpenPosMeasure l.group
  have hFinite : μ univ ≠ ⊤ := by rw [hTotal]; exact ENNReal.ofReal_ne_top
  have hGeo (i : I) : closure (interior (Y i)) = Y i ∧ μ (interior (Y i)) = μ (Y i) ∧
      ∃ n : ℕ, 0 < n ∧ μ (Y i) = ENNReal.ofReal (2 * Real.pi * (n : ℝ)) :=
    actual_original_hull_regular_euler_area Γ l hFinite i.val.region i.val.base i.val.base_mem
      i.val.region_open i.val.region_connected i.val.closure_compact i.val.frontier_smooth i.val.monodromy_noncyclic
  choose n hn using fun i => (hGeo i).2.2
  exact exists_finite_quantized_core_union μ (by positivity) hTotal label Y n
    (fun i => (hGeo i).1) (fun i => (hn i).2) (fun i => (hGeo i).2.1) (fun i => (hn i).1)
    (actual_sign_core_domains_disjoint Γ l) (actual_sign_core_domains_directed Γ l hCont hSmooth)

/-- The original strict signed domains and their simultaneous local
persistence yield the actual antipodal dimension inequality. -/
theorem actual_signed_core_dimension_bound
    {d N : ℕ} (hTotal : μ univ = ENNReal.ofReal (2 * Real.pi * (N : ℝ)))
    (F : paramSphere d × Q → ℝ) (hF : Continuous F)
    (hOdd : ∀ t q, F (euclideanUnitSphereAntipode t,q) = -F (t,q))
    (hSmooth : ∀ (t : paramSphere d) (z : ℍ), ContDiffAt ℝ (⊤ : ENat) (realComplexLift l.group (fun q => F (t,q))) (z : ℂ))
    (hNon : ∀ t, Nonempty (PositiveCoreDomain Γ l (fun q => F (t,q))) ∨
      Nonempty (PositiveCoreDomain Γ l (fun q => -F (t,q)))) : d ≤ N := by
  let P (t : paramSphere d) := ⋃ i : PositiveCoreDomain Γ l (fun q => F (t,q)), i.val.hull Γ l
  let M (t : paramSphere d) := ⋃ i : PositiveCoreDomain Γ l (fun q => -F (t,q)), i.val.hull Γ l
  let : Measure.IsOpenPosMeasure (OrbitSurface.area l.group) := WP.V5.Task2.CriticalMoving.ActualOperator.actual_surfaceArea_isOpenPosMeasure l.group
  have hFin : μ univ ≠ ⊤ := by rw [hTotal]; exact ENNReal.ofReal_ne_top
  have hCont (t : paramSphere d) : Continuous (fun q => F (t,q)) := hF.comp (continuous_const.prodMk continuous_id)
  have hPS := fun t => actual_positive_core_union_properties Γ l hTotal _ (hCont t) (hSmooth t)
  have hNFun (t : paramSphere d) : (fun q => -F (t,q)) = fun q => F (euclideanUnitSphereAntipode t,q) :=
    funext fun q => (hOdd t q).symm
  have hMS := fun t => actual_positive_core_union_properties Γ l hTotal (fun q => -F (t,q))
    ((hCont t).neg) (by rw [hNFun t]; exact hSmooth (euclideanUnitSphereAntipode t))
  choose IP hIP hPR hPI p hp hPositive using hPS
  choose IM hIM hMR hMI m hm hNegative using hMS
  have hLocal : ∀ t, ∀ᶠ u in 𝓝 t, P t ⊆ P u ∧ M t ⊆ M u := by
    intro t
    have hPL := locally_contained_hull_of_finite_compact_sign_witnesses F hF t
      (fun i : ActualSignCoreDomain Γ l => closure i.region) (ActualSignCoreDomain.hull Γ l)
      (fun i => i.closure_compact) (IP t) (hIP t)
    have hML := locally_contained_hull_of_finite_compact_sign_witnesses (fun z => -F z) hF.neg t
      (fun i : ActualSignCoreDomain Γ l => closure i.region) (ActualSignCoreDomain.hull Γ l)
      (fun i => i.closure_compact) (IM t) (hIM t)
    exact hPL.and hML
  apply dimension_le_of_signed_core_family μ (by positivity) hTotal P M p m hPR hMR hp hm hPI hMI
  · intro t
    rw [show P t = (⋃ i ∈ IP t, i.val.hull Γ l) from (hIP t).symm,
      show M t = (⋃ i ∈ IM t, i.val.hull Γ l) from (hIM t).symm]
    exact actual_finite_signed_unions_interiors_disjoint Γ l hFin _ _
  · intro t
    constructor
    · unfold P M
      rw [hNFun t]
    · unfold P M
      have he : (fun q => -F (euclideanUnitSphereAntipode t,q)) = fun q => F (t,q) :=
        funext fun q => by rw [hOdd, neg_neg]
      rw [he]
  · intro t
    rcases hNon t with h | h
    · exact Nat.add_pos_left (hPositive t h) _
    · exact Nat.add_pos_right _ (hNegative t h)
  · exact hLocal

end WP.V5.Spectral.Classical

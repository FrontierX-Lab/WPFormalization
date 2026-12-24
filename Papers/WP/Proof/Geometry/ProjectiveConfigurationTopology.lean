import Papers.WP.Proof.Geometry.ProjectiveConfiguration
import Papers.WP.Proof.Geometry.ProjectiveQuadrupleTopology

/-! Natural product/subspace topology and actual orbit quotient topology for
arbitrary finite ordered projective configurations. Continuity is reduced
coordinate by coordinate to the already constructed genuine four-point
cross-ratio, including neighborhoods of infinity. -/

noncomputable section
namespace WP.Geometry.ProjectiveConfiguration

open Matrix OnePoint Set Topology
open scoped Topology

instance configurationTopology {K : Type*} [TopologicalSpace K] {n : ℕ} :
    TopologicalSpace (Configuration K n) :=
  TopologicalSpace.induced (fun p : Configuration K n => (p : Fin (3 + n) → OnePoint K))
    inferInstance

/-- The actual affine tuple, viewed in the ordinary product `Kⁿ`. -/
def parameterTuple {K : Type*} [Field K] {n : ℕ} (z : Parameter K n) : Fin n → K :=
  fun i => (z i).val

instance parameterTopology {K : Type*} [Field K] [TopologicalSpace K] {n : ℕ} :
    TopologicalSpace (Parameter K n) :=
  TopologicalSpace.induced parameterTuple inferInstance

instance orbitQuotientTopology {K : Type*} [Field K] [DecidableEq K]
    [TopologicalSpace K] {n : ℕ} : TopologicalSpace (OrbitQuotient K n) :=
  inferInstanceAs (TopologicalSpace
    (MulAction.orbitRel.Quotient (ProjGenLinGroup (Fin 2) K) (Configuration K n)))

theorem continuous_eval {K : Type*} [TopologicalSpace K] {n : ℕ} (i : Fin (3 + n)) :
    Continuous (fun p : Configuration K n => p i) :=
  (continuous_apply i).comp continuous_induced_dom

theorem configuration_isEmbedding {K : Type*} [TopologicalSpace K] {n : ℕ} :
    IsEmbedding (fun p : Configuration K n => (p : Fin (3 + n) → OnePoint K)) := by
  refine ⟨⟨rfl⟩, ?_⟩
  intro p q h
  exact Function.Embedding.ext (congrFun h)

theorem configuration_range {K : Type*} {n : ℕ} :
    range (fun p : Configuration K n => (p : Fin (3 + n) → OnePoint K)) =
      {f | Function.Injective f} := by
  ext f
  constructor
  · rintro ⟨p, rfl⟩
    exact p.injective
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

theorem continuous_configuration_iff {K A : Type*} [TopologicalSpace K]
    [TopologicalSpace A] {n : ℕ} (f : A → Configuration K n) :
    Continuous f ↔ ∀ i, Continuous (fun a => f a i) := by
  rw [continuous_induced_rng]
  exact continuous_pi_iff

theorem continuous_parameter_eval {K : Type*} [Field K] [TopologicalSpace K]
    {n : ℕ} (i : Fin n) : Continuous (fun z : Parameter K n => (z i).val) := by
  exact (continuous_apply i).comp
    (show Continuous (parameterTuple (K := K) (n := n)) from continuous_induced_dom)

theorem parameterTuple_injective {K : Type*} [Field K] {n : ℕ} :
    Function.Injective (parameterTuple (K := K) (n := n)) := by
  intro p q h
  ext i
  exact congrFun h i

theorem parameter_isEmbedding {K : Type*} [Field K] [TopologicalSpace K] {n : ℕ} :
    IsEmbedding (parameterTuple (K := K) (n := n)) :=
  ⟨⟨rfl⟩, parameterTuple_injective⟩

theorem parameter_range {K : Type*} [Field K] {n : ℕ} :
    range (parameterTuple (K := K) (n := n)) =
      {f | Function.Injective f ∧ ∀ i, f i ≠ 0 ∧ f i ≠ 1} := by
  ext f
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨?_, fun i => (z i).property⟩
    intro i j h
    exact z.injective (Subtype.ext h)
  · rintro ⟨hinj, havoid⟩
    refine ⟨⟨fun i => ⟨f i, havoid i⟩, ?_⟩, rfl⟩
    intro i j h
    exact hinj (congrArg Subtype.val h)

theorem continuous_parameter_iff {K A : Type*} [Field K] [TopologicalSpace K]
    [TopologicalSpace A] {n : ℕ} (f : A → Parameter K n) :
    Continuous f ↔ ∀ i, Continuous (fun a => (f a i).val) := by
  rw [continuous_induced_rng]
  exact continuous_pi_iff

/-- The concrete affine configuration locus: no collisions and no coordinates zero or one. -/
def affineLocus (K : Type*) [Field K] (n : ℕ) : Set (Fin n → K) :=
  {f | Function.Injective f ∧ ∀ i, f i ≠ 0 ∧ f i ≠ 1}

theorem isOpen_affineLocus {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]
    (n : ℕ) : IsOpen (affineLocus K n) := by
  have hinj : IsOpen {f : Fin n → K | Function.Injective f} := by
    have he : {f : Fin n → K | Function.Injective f} =
        ⋂ i : Fin n, ⋂ j : Fin n, {f : Fin n → K | i ≠ j → f i ≠ f j} := by
      ext f
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro hf i j hij h
        exact hij (hf h)
      · intro hf i j h
        by_contra hij
        exact hf i j hij h
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases hij : i = j
    · simp [hij]
    · have heq : {f : Fin n → K | i ≠ j → f i ≠ f j} = {f | f i ≠ f j} := by
        ext f
        exact ⟨fun h => h hij, fun h _ => h⟩
      rw [heq]
      exact isOpen_ne_fun (continuous_apply i : Continuous (fun f : Fin n → K => f i))
        (continuous_apply j)
  have havoid : IsOpen {f : Fin n → K | ∀ i, f i ≠ 0 ∧ f i ≠ 1} := by
    rw [show {f : Fin n → K | ∀ i, f i ≠ 0 ∧ f i ≠ 1} =
        ⋂ i : Fin n, {f : Fin n → K | f i ≠ 0 ∧ f i ≠ 1} by ext; simp]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_ne_fun (continuous_apply i) continuous_const).inter
      (isOpen_ne_fun (continuous_apply i) continuous_const)
  exact hinj.inter havoid

def parameterHomeomorphAffineLocus {K : Type*} [Field K] [TopologicalSpace K] {n : ℕ} :
    Parameter K n ≃ₜ affineLocus K n :=
  parameter_isEmbedding.toHomeomorph.trans (Homeomorph.setCongr parameter_range)

theorem continuous_quadruple {K : Type*} [TopologicalSpace K] {n : ℕ} (i : Fin n) :
    Continuous (fun p : Configuration K n => quadruple p i) := by
  apply (ProjectiveQuadruple.continuous_configuration_iff _).mpr
  intro j
  exact continuous_eval (fourLabels i j)

variable {K : Type*} [NormedField K] [ProperSpace K] [DecidableEq K] {n : ℕ}

theorem continuous_coordinates [Infinite K] : Continuous (coordinates (K := K) (n := n)) := by
  apply (continuous_parameter_iff _).mpr
  intro i
  exact ProjectiveQuadruple.continuous_crossRatioValue.comp (continuous_quadruple i)

omit [ProperSpace K] [DecidableEq K] in
theorem continuous_canonical : Continuous (canonical (K := K) (n := n)) := by
  apply (continuous_configuration_iff _).mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [canonical_first] using
      (continuous_const : Continuous (fun _ : Parameter K n => ProjectiveTriple.standard K j))
  · simp only [canonical_tail]
    exact OnePoint.continuous_coe.comp (continuous_parameter_eval j)

omit [ProperSpace K] in
theorem projection_isQuotientMap : IsQuotientMap (projection (K := K) (n := n)) :=
  isQuotientMap_quotient_mk'

theorem continuous_quotientCoordinates [Infinite K] :
    Continuous (quotientCoordinates (K := K) (n := n)) :=
  projection_isQuotientMap.continuous_iff.mpr continuous_coordinates

/-- The genuine finite labeled PGL₂ configuration quotient with its natural topology. -/
def quotientHomeomorphParameter [Infinite K] : OrbitQuotient K n ≃ₜ Parameter K n where
  toEquiv := quotientEquivParameter
  continuous_toFun := continuous_quotientCoordinates
  continuous_invFun := projection_isQuotientMap.continuous.comp continuous_canonical

def complexQuotientHomeomorph (n : ℕ) : OrbitQuotient ℂ n ≃ₜ Parameter ℂ n :=
  quotientHomeomorphParameter

/-- The actual natural complex orbit quotient is an explicit open subset of `ℂⁿ`. -/
def complexQuotientHomeomorphAffineLocus (n : ℕ) :
    OrbitQuotient ℂ n ≃ₜ affineLocus ℂ n :=
  (complexQuotientHomeomorph n).trans parameterHomeomorphAffineLocus


end WP.Geometry.ProjectiveConfiguration

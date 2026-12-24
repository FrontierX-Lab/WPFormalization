import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualSourceTarget
import Papers.WP.Proof.External.ActualResidualScattering
import Papers.WP.Proof.Spectral.ResidueRank.Actual
import Papers.WP.Proof.Spectral.V5ActualLaplacian

/-! OWN finite counting, using the literal actual meromorphic divisor and
the literal full L2 point measure. No topological count, multiplicity bound,
classical residue producer or new admission is assumed as a desired field.
The ordinary Laurent/Gram/eigensection data stay explicit. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane ENNReal BigOperators Topology
namespace WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
open Set MeasureTheory Filter WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ResidualPoleProposal
open WP.V5.Task2.CriticalMoving.PartialSpectral

/-- The area normalization is already proved for this actual quotient and
its genuine topological finite-type model. It is not another classical leaf. -/
theorem actual_topological_count_area
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hTopology : ResidualClassicalProposal.ClassicalActualSmallSpectrumTopologicalTarget Γ hG) :
    pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) ≤
      ENNReal.ofReal ((OrbitSurface.area Γ univ).toReal / (2 * Real.pi)) := by
  have harea : (OrbitSurface.area Γ univ).toReal / (2 * Real.pi) =
      (CompleteFiniteType.negativeEuler Γ hf : ℝ) := by
    rw [CompleteFiniteType.geometric_gauss_bonnet Γ hf, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  rw [harea]
  simpa only [ENNReal.ofReal_natCast] using hTopology hf

lemma independent_card_le_multiplicity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (lam : ℝ) (q : ℕ) (u : Fin q → H)
    (hu : LinearIndependent ℂ u) (hmem : ∀ i, u i ∈ eigenspace A lam) :
    (q : ℝ≥0∞) ≤ multiplicity A lam := by
  exact le_iSup_of_le q (le_iSup_of_le ⟨u, hu, hmem⟩ le_rfl)

lemma multiplicity_le_point_atom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (lam : ℝ) :
    multiplicity A lam ≤ pointSpectralMeasure A {lam} := by
  have h := Measure.le_sum (fun x : ℝ => multiplicity A x • Measure.dirac x) lam
  have hh := h ({lam} : Set ℝ)
  simpa only [pointSpectralMeasure, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_singleton lam), smul_eq_mul, mul_one] using hh

lemma finite_independent_count_le_point_measure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (A : H →ₗ.[ℂ] H) (T : Finset ι)
    (lam : ι → ℝ) (hinj : Set.InjOn lam (T : Set ι))
    (q : ι → ℕ) (u : ∀ x, Fin (q x) → H)
    (hu : ∀ x ∈ T, LinearIndependent ℂ (u x))
    (hmem : ∀ x ∈ T, ∀ i, u x i ∈ eigenspace A (lam x))
    (W : Set ℝ) (hW : ∀ x ∈ T, lam x ∈ W) :
    (∑ x ∈ T, (q x : ℝ≥0∞)) ≤ pointSpectralMeasure A W := by
  classical
  let μ := pointSpectralMeasure A
  have hdis : PairwiseDisjoint (T : Set ι) (fun x => ({lam x} : Set ℝ)) := by
    intro x hx y hy hne
    exact disjoint_singleton.mpr (fun h => hne (hinj hx hy h))
  calc
    _ ≤ ∑ x ∈ T, μ {lam x} := Finset.sum_le_sum (fun x hx =>
      (independent_card_le_multiplicity A (lam x) (q x) (u x) (hu x hx) (hmem x hx)).trans
        (multiplicity_le_point_atom A (lam x)))
    _ = μ (⋃ x ∈ T, {lam x}) := (measure_biUnion_finset hdis
      (fun _ _ => measurableSet_singleton _)).symm
    _ ≤ μ W := measure_mono (iUnion_subset fun x => iUnion_subset fun hx =>
      singleton_subset_iff.mpr (hW x hx))

/-- The finite basis and Gram factor are constructed from genuine residue
classes in a given submodule. -/
theorem residue_classes_submodule_gram_basis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : Submodule ℂ H) (n : ℕ) (w : Fin n → H)
    (hw : ∀ a, w a ∈ W) :
    ∃ (q : ℕ) (B : Matrix (Fin n) (Fin q) ℂ) (u : Fin q → H),
      LinearIndependent ℂ u ∧ (∀ i, u i ∈ W) ∧
      ∀ a b, (B * B.conjTranspose) a b = inner ℂ (w b) (w a) := by
  classical
  let V := Submodule.span ℂ (Set.range w)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  let e := stdOrthonormalBasis ℂ V
  let v : Fin n → V := fun a => ⟨w a, Submodule.subset_span ⟨a, rfl⟩⟩
  let u : Fin (Module.finrank ℂ V) → H := fun i => (e i : H)
  let B : Matrix (Fin n) (Fin (Module.finrank ℂ V)) ℂ :=
    fun a i => inner ℂ (e i) (v a)
  have hV : V ≤ W := Submodule.span_le.mpr (by
    rintro _ ⟨a, rfl⟩
    exact hw a)
  refine ⟨Module.finrank ℂ V, B, u, ?_, ?_, ?_⟩
  · exact e.orthonormal.linearIndependent.map' V.subtype (by simp)
  · intro i
    exact hV (e i).property
  · intro a b
    change (∑ i, inner ℂ (e i) (v a) * star (inner ℂ (e i) (v b))) =
      inner ℂ (v b) (v a)
    have hs (i) : star (inner ℂ (e i) (v b)) = inner ℂ (v b) (e i) := by
      simpa only [starRingEnd_apply] using inner_conj_symm (v b) (e i)
    simp_rw [hs]
    simpa only [mul_comm] using e.sum_inner_mul_inner (v b) (v a)

/-- The finite Gram basis retains the original eigenspace. -/
theorem residue_classes_gram_basis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (lam : ℝ) (n : ℕ) (w : Fin n → H)
    (hw : ∀ a, w a ∈ eigenspace A lam) :
    ∃ (q : ℕ) (B : Matrix (Fin n) (Fin q) ℂ) (u : Fin q → H),
      LinearIndependent ℂ u ∧ (∀ i, u i ∈ eigenspace A lam) ∧
      ∀ a b, (B * B.conjTranspose) a b = inner ℂ (w b) (w a) :=
  residue_classes_submodule_gram_basis (eigenspace A lam) n w hw

/-- A finite list of actual real determinant poles can use the local
orders at its listed values. Meromorphicity at other points is extraneous
to the finite count on the original full low point spectrum. -/
theorem actual_real_pole_count_le_full_point_measure
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E)
    (M : ℕ) (s : Fin M → ℝ) (hs : ∀ j, 1 / 2 < s j ∧ s j ≤ 1)
    (hOrder : ∀ x ∈ Finset.univ.image s, 0 < poleMultiplicity s (x : ℂ) →
      meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) =
        ((-(poleMultiplicity s (x : ℂ) : ℤ)) : WithTop ℤ))
    (q : ℝ → ℕ) (B : ∀ x, Matrix (Fin C.count) (Fin (q x)) ℂ)
    (alpha : ℝ → ℂ) (Hreg : ℝ → ℂ → Matrix (Fin C.count) (Fin C.count) ℂ)
    (u : ∀ x, Fin (q x) → ActualOperator.H Γ)
    (hH : ∀ x ∈ Finset.univ.image s, ∀ i j,
      AnalyticAt ℂ (fun z => Hreg x z i j) (x : ℂ))
    (hLaurent : ∀ x ∈ Finset.univ.image s,
      scatteringMatrix Γ C E =ᶠ[𝓝[≠] (x : ℂ)]
        (fun z => Hreg x z + (z - (x : ℂ))⁻¹ • (alpha x • (B x * (B x).conjTranspose))))
    (hu : ∀ x ∈ Finset.univ.image s, LinearIndependent ℂ (u x))
    (hmem : ∀ x ∈ Finset.univ.image s, ∀ i,
      u x i ∈ eigenspace (ActualOperator.laplacian Γ hG) (x * (1 - x))) :
    (M : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) := by
  classical
  let T := Finset.univ.image s
  have hT (x : ℝ) (hx : x ∈ T) : 1 / 2 < x ∧ x ≤ 1 := by
    obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hx
    exact hs j
  have hcount (x : ℝ) (hx : x ∈ T) : 0 < poleMultiplicity s (x : ℂ) := by
    obtain ⟨j, _hj, hj⟩ := Finset.mem_image.mp hx
    unfold poleMultiplicity
    exact Finset.card_pos.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]⟩
  have hq (x : ℝ) (hx : x ∈ T) : poleMultiplicity s (x : ℂ) ≤ q x := by
    have ho := hOrder x hx (hcount x hx)
    have hb := (WP.V5.Stage1.ResidueRank.actual_scattering_gram_pole_order_bound Γ C E hE
      (q x) (B x) (alpha x) (Hreg x) (x : ℂ) (hH x hx) (hLaurent x hx)).2
    rw [ho] at hb
    have hz := WithTop.coe_le_coe.mp hb
    exact_mod_cast neg_le_neg_iff.mp hz
  have hsum : M = ∑ x ∈ T, poleMultiplicity s (x : ℂ) := by
    simpa only [T, poleMultiplicity, Complex.ofReal_inj, Finset.card_univ, Fintype.card_fin]
      using Finset.card_eq_sum_card_image s (Finset.univ : Finset (Fin M))
  have hinj : Set.InjOn (fun x : ℝ => x * (1 - x)) (T : Set ℝ) := by
    intro x hx y hy he
    have hfac : (x - y) * (1 - x - y) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hxy | hxy
    · exact sub_eq_zero.mp hxy
    · have hh := (hT x hx).1
      have hh' := (hT y hy).1
      linarith
  calc
    (M : ℝ≥0∞) = ∑ x ∈ T, (poleMultiplicity s (x : ℂ) : ℝ≥0∞) := by
      exact_mod_cast hsum
    _ ≤ ∑ x ∈ T, (q x : ℝ≥0∞) := Finset.sum_le_sum (fun x hx => by exact_mod_cast hq x hx)
    _ ≤ _ := finite_independent_count_le_point_measure (ActualOperator.laplacian Γ hG)
      T (fun x => x * (1 - x)) hinj q u hu hmem (Ico 0 (1 / 4)) (by
        intro x hx
        have hh := hT x hx
        constructor
        · exact mul_nonneg (by linarith) (by linarith)
        · nlinarith [sq_pos_of_pos (sub_pos.mpr hh.1)])

/-- Read the same bound from the original full half-plane divisor. -/
theorem actual_pole_count_le_full_point_measure
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E)
    (M : ℕ) (s : Fin M → ℝ) (hs : ∀ j, 1 / 2 < s j ∧ s j ≤ 1)
    (hdict : actualPoleDictionary (scatteringDeterminant Γ C E) s)
    (q : ℝ → ℕ) (B : ∀ x, Matrix (Fin C.count) (Fin (q x)) ℂ)
    (alpha : ℝ → ℂ) (Hreg : ℝ → ℂ → Matrix (Fin C.count) (Fin C.count) ℂ)
    (u : ∀ x, Fin (q x) → ActualOperator.H Γ)
    (hH : ∀ x ∈ Finset.univ.image s, ∀ i j,
      AnalyticAt ℂ (fun z => Hreg x z i j) (x : ℂ))
    (hLaurent : ∀ x ∈ Finset.univ.image s,
      scatteringMatrix Γ C E =ᶠ[𝓝[≠] (x : ℂ)]
        (fun z => Hreg x z + (z - (x : ℂ))⁻¹ • (alpha x • (B x * (B x).conjTranspose))))
    (hu : ∀ x ∈ Finset.univ.image s, LinearIndependent ℂ (u x))
    (hmem : ∀ x ∈ Finset.univ.image s, ∀ i,
      u x i ∈ eigenspace (ActualOperator.laplacian Γ hG) (x * (1 - x))) :
    (M : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) := by
  apply actual_real_pole_count_le_full_point_measure Γ C E hG hE M s hs ?_
    q B alpha Hreg u hH hLaurent hu hmem
  intro x hx hpos
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  have ha := hdict (s i : ℂ) (by simpa only [Complex.ofReal_re] using (hs i).1)
  exact ha.2.2 (ha.2.1.mpr hpos)

/-- Use the genuine residue Gram and the literal determinant orders on
the listed real pole support. The rank and independent eigenstates are
constructed on the same original Laplacian. -/
theorem actual_residue_producer_real_pole_count
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (M : ℕ) (s : Fin M → ℝ) (hs : ∀ j, 1 / 2 < s j ∧ s j ≤ 1)
    (hOrder : ∀ x ∈ Finset.univ.image s, 0 < poleMultiplicity s (x : ℂ) →
      meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) =
        ((-(poleMultiplicity s (x : ℂ) : ℤ)) : WithTop ℤ))
    (hResidue : ResidualClassicalProposal.ClassicalActualResidueGramTarget Γ C E hG) :
    (M : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) := by
  classical
  let T := Finset.univ.image s
  have data (x : ℝ) :
      ∃ (q : ℕ) (B : Matrix (Fin C.count) (Fin q) ℂ)
        (Hreg : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ)
        (u : Fin q → ActualOperator.H Γ),
        x ∈ T →
          (∀ i j, AnalyticAt ℂ (fun z => Hreg z i j) (x : ℂ)) ∧
          scatteringMatrix Γ C E =ᶠ[𝓝[≠] (x : ℂ)]
            (fun z => Hreg z + (z - (x : ℂ))⁻¹ • (B * B.conjTranspose)) ∧
          LinearIndependent ℂ u ∧
          ∀ i, u i ∈ eigenspace (ActualOperator.laplacian Γ hG) (x * (1 - x)) := by
    by_cases hx : x ∈ T
    · have hrange : 1 / 2 < x ∧ x ≤ 1 := by
        obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hx
        exact hs j
      obtain ⟨w, R, Hreg, hw, _hPhysicalResidues, hGram, hH, hLa⟩ :=
        hResidue hE hf x hrange.1 hrange.2
      obtain ⟨q, B, u, hu, hmem, hB⟩ := residue_classes_gram_basis
        (ActualOperator.laplacian Γ hG) (x * (1 - x)) C.count w hw
      have hR : B * B.conjTranspose = R := by
        ext a b
        exact (hB a b).trans (hGram a b).symm
      refine ⟨q, B, Hreg, u, ?_⟩
      intro _
      exact ⟨hH, by simpa only [hR] using hLa, hu, hmem⟩
    · exact ⟨0, 0, fun _ => 0, fun i => Fin.elim0 i, fun h => (hx h).elim⟩
  choose q B Hreg u hdata using data
  apply actual_real_pole_count_le_full_point_measure Γ C E hG hE M s hs hOrder
    q B (fun _ => 1) Hreg u
  · intro x hx
    exact (hdata x hx).1
  · intro x hx
    simpa only [one_smul] using (hdata x hx).2.1
  · intro x hx
    exact (hdata x hx).2.2.1
  · intro x hx
    exact (hdata x hx).2.2.2

/-- The original full-divisor case of the real-pole count. -/
theorem actual_residue_producer_pole_count
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (M : ℕ) (s : Fin M → ℝ) (hs : ∀ j, 1 / 2 < s j ∧ s j ≤ 1)
    (hdict : actualPoleDictionary (scatteringDeterminant Γ C E) s)
    (hResidue : ResidualClassicalProposal.ClassicalActualResidueGramTarget Γ C E hG) :
    (M : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ico 0 (1 / 4)) := by
  apply actual_residue_producer_real_pole_count Γ C E hG hE hf M s hs ?_ hResidue
  intro x hx hpos
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  have ha := hdict (s i : ℂ) (by simpa only [Complex.ofReal_re] using (hs i).1)
  exact ha.2.2 (ha.2.1.mpr hpos)

/-- The actual residual determinant divisor satisfies the original topological
count, with both zero and positive modes in the spectral comparison. -/
theorem actual_pole_dictionary_topological_count
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (M : ℕ) (s : Fin M → ℝ) (hs : ∀ j, 1 / 2 < s j ∧ s j ≤ 1)
    (hdict : actualPoleDictionary (scatteringDeterminant Γ C E) s) :
    M ≤ CompleteFiniteType.negativeEuler Γ hf := by
  have hM := actual_residue_producer_pole_count Γ C E hG hE hf M s hs hdict
    (Classical.actual_eisenstein_residue_gram Γ C E hG)
  have hTop := hM.trans (Classical.actual_full_small_point_count Γ hG hf)
  exact_mod_cast hTop

end WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount

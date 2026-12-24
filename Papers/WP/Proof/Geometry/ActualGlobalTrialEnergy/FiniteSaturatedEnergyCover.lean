import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualSaturatedPieceEnergy

/-! The actual quotient saturation of a Borel cell is Borel. A finite true
saturation cover bounds the entire original fundamental-domain integral by
the interior part plus the true cell integrals, with no translate-count loss. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel

theorem actual_quotient_saturation_measurable (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (S : Set ℍ) (hS : MeasurableSet S) :
    MeasurableSet (OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S)) := by
  have he : OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S) =
      ⋃ gamma : Gamma, (fun z : ℍ => gamma • z) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨gamma, hgamma⟩ := (OrbitSurface.projection_eq_iff Gamma z x).mp he.symm
      apply mem_iUnion.mpr
      refine ⟨gamma, ?_⟩
      change gamma • z ∈ S
      rwa [hgamma]
    · intro hz
      obtain ⟨gamma, hgamma⟩ := mem_iUnion.mp hz
      exact ⟨gamma • z, hgamma, OrbitSurface.projection_smul Gamma gamma z⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro gamma
  exact hS.preimage (Homeomorph.smul (gamma : SL(2, ℝ))).continuous.measurable

theorem finite_saturated_FD_energy_cover {I : Type*} [Finite I]
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C D : Set ℍ) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (S : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i))
    (hinj : ∀ i, InjOn (OrbitSurface.projection Gamma) (S i))
    (hcover : C ⊆ D ∪ ⋃ i, OrbitSurface.projection Gamma ⁻¹'
      (OrbitSurface.projection Gamma '' S i))
    (f : ℍ → ℝ≥0∞) (hf : AEMeasurable f volume)
    (hinvariant : ∀ gamma : Gamma, ∀ᵐ z ∂volume, f (gamma • z) = f z) :
    (∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ C, f z) ≤
      (∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ D, f z) + ∑' i, ∫⁻ z in S i, f z := by
  classical
  let := Fintype.ofFinite I
  let T (i : I) := OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S i)
  have hm (i : I) : MeasurableSet (T i) := actual_quotient_saturation_measurable Gamma (S i) (hS i)
  have hpoint (z : ℍ) : C.indicator f z ≤ D.indicator f z + ∑ i, (T i).indicator f z := by
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz]
      rcases hcover hz with hzd | hzt
      · rw [indicator_of_mem hzd]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => bot_le)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hzt
        have hs : f z ≤ ∑ j, (T j).indicator f z := by
          calc
            f z = (T i).indicator f z := (indicator_of_mem hi f).symm
            _ ≤ ∑ j, (T j).indicator f z :=
              Finset.single_le_sum (fun j _ => (bot_le : 0 ≤ (T j).indicator f z))
                (Finset.mem_univ i)
        exact hs.trans (le_add_of_nonneg_left bot_le)
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hmono := lintegral_mono hpoint (μ := volume.restrict (OrbitSurface.fundamentalDomain Gamma))
  rw [lintegral_add_left' (hf.indicator hD).restrict,
    lintegral_finsetSum' Finset.univ (fun i _ => (hf.indicator (hm i)).restrict)] at hmono
  have hleft : (∫⁻ z in OrbitSurface.fundamentalDomain Gamma, C.indicator f z) =
      ∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ C, f z := by
    rw [lintegral_indicator hC, Measure.restrict_restrict hC, inter_comm]
  have hright : (∫⁻ z in OrbitSurface.fundamentalDomain Gamma, D.indicator f z) =
      ∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ D, f z := by
    rw [lintegral_indicator hD, Measure.restrict_restrict hD, inter_comm]
  rw [hleft, hright] at hmono
  rw [tsum_fintype]
  convert hmono using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  exact actual_injective_lintegral_eq_saturated_FD Gamma (S i) (hS i) (hinj i) f hf hinvariant

/-- Remove from the base the mutually disjoint old cells already copied
into the extension strips. All integrals are on the same quotient and the
placement of each old cell is relative to its own extension strip. -/
theorem finite_saturated_FD_energy_cover_erase_overlap {I : Type*} [Finite I]
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C D : Set ℍ) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (S T : I → Set ℍ) (hS : ∀ i, MeasurableSet (S i)) (hT : ∀ i, MeasurableSet (T i))
    (hinj : ∀ i, InjOn (OrbitSurface.projection Gamma) (S i)) (hTS : ∀ i, T i ⊆ S i)
    (hold : ∀ i, OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' T i) ⊆ D)
    (hdisj : Pairwise fun i j => Disjoint (OrbitSurface.projection Gamma '' T i)
      (OrbitSurface.projection Gamma '' T j))
    (hcover : C ⊆ D ∪ ⋃ i, OrbitSurface.projection Gamma ⁻¹'
      (OrbitSurface.projection Gamma '' S i))
    (f : ℍ → ℝ≥0∞) (hf : AEMeasurable f volume)
    (hinvariant : ∀ gamma : Gamma, ∀ᵐ z ∂volume, f (gamma • z) = f z) :
    (∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ C, f z) +
        (∑' i, ∫⁻ z in T i, f z) ≤
      (∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ D, f z) +
        (∑' i, ∫⁻ z in S i, f z) := by
  classical
  let F := OrbitSurface.fundamentalDomain Gamma
  let O (i : I) := OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' T i)
  let B := ⋃ i, O i
  have hO (i : I) : MeasurableSet (O i) := actual_quotient_saturation_measurable Gamma (T i) (hT i)
  have hB : MeasurableSet B := MeasurableSet.iUnion hO
  have hBD : B ⊆ D := iUnion_subset hold
  have hsplit : C ⊆ (D \ B) ∪ ⋃ i,
      OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S i) := by
    intro z hz
    by_cases h : z ∈ B
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i, image_mono (hTS i) hi⟩)
    · exact (hcover hz).imp_left (fun hzD => ⟨hzD,h⟩)
  have hbudget := finite_saturated_FD_energy_cover Gamma C (D \ B) hC (hD.diff hB)
    S hS hinj hsplit f hf hinvariant
  have hsum : (∑' i, ∫⁻ z in T i, f z) = ∫⁻ z in F ∩ B, f z := by
    rw [inter_iUnion]
    have hSat : Pairwise fun i j => Disjoint (F ∩ O i) (F ∩ O j) := by
      intro i j hij
      exact ((hdisj hij).preimage (OrbitSurface.projection Gamma)).mono inter_subset_right inter_subset_right
    rw [lintegral_iUnion (fun i => (OrbitSurface.measurable_fundamentalDomain Gamma).inter (hO i)) hSat]
    apply tsum_congr
    intro i
    rw [actual_injective_lintegral_eq_saturated_FD Gamma (T i) (hT i) ((hinj i).mono (hTS i))
      f hf hinvariant, lintegral_indicator (hO i), Measure.restrict_restrict (hO i), inter_comm]
  have hsep : Disjoint (F ∩ (D \ B)) (F ∩ B) := by
    apply disjoint_left.mpr
    intro z hz hzb
    exact hz.2.2 hzb.2
  have hunion : (F ∩ (D \ B)) ∪ (F ∩ B) = F ∩ D := by
    ext z
    constructor
    · rintro (h | h)
      · exact ⟨h.1,h.2.1⟩
      · exact ⟨h.1,hBD h.2⟩
    · intro h
      by_cases hb : z ∈ B
      · exact Or.inr ⟨h.1,hb⟩
      · exact Or.inl ⟨h.1,h.2,hb⟩
  have hdecomp : (∫⁻ z in F ∩ (D \ B), f z) + ∫⁻ z in F ∩ B, f z =
      ∫⁻ z in F ∩ D, f z := by
    rw [← lintegral_union ((OrbitSurface.measurable_fundamentalDomain Gamma).inter hB) hsep, hunion]
  rw [hsum]
  calc
    _ ≤ ((∫⁻ z in F ∩ (D \ B), f z) + ∑' i, ∫⁻ z in S i, f z) +
        ∫⁻ z in F ∩ B, f z := add_le_add_left hbudget _
    _ = _ := by rw [add_right_comm, hdecomp]

end WP.V5.Stage1.FermiCollar

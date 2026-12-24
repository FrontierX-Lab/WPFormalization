import Papers.WP.Proof.Geometry.ActualCuspAnnuli
import Papers.WP.Proof.Geometry.ActualParabolicTruncation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

/-- A nonzero signed frame of the same actual parabolic element, not of a
new model element or an assumed primitive root. -/
theorem exists_nonzero_parabolic_frame (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ) :
    ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) := by
  obtain ⟨P, q, hform⟩ := exists_signed_unipotent_frame γ hγ.2.1
  let Γ' := HyperbolicCollar.conjugatedGroup Γ P
  let : IsCancelSMul Γ' ℍ := HyperbolicCollar.conjugatedGroup_free Γ P
  let E : Γ ≃* Γ' := toFrameEquiv Γ P
  have hne : E γ ≠ 1 := by
    intro hh
    exact hγ.1 (E.injective (by simpa using hh))
  exact ⟨P, q, signed_parameter_ne_zero Γ' (E γ) q hne hform, hform⟩

/-- The same original unoriented primitive parabolic conjugacy classes
index the genuine cusp regions at every threshold. -/
def cuspClassRegionAt (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (e : ℝ) : ParabolicCuspClass Γ → Set (OrbitSurface Γ) :=
  Quotient.lift (fun γ : primitiveParabolics Γ => cuspRegion Γ e γ.val)
    (fun γ δ h => cuspRegion_eq_of_conjugate_or_inverse Γ e γ.val δ.val
      ((cuspRegion_eq_iff_conjugate_or_inverse Γ (1 / 4) (by norm_num) (by norm_num)
        γ.val δ.val γ.property δ.property).mp h))

@[simp] theorem cuspClassRegionAt_mk (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (e : ℝ) (γ : primitiveParabolics Γ) :
    cuspClassRegionAt Γ e (Quotient.mk (parabolicCuspSetoid Γ) γ) = cuspRegion Γ e γ.val := rfl

theorem cuspClassRegionAt_quarter (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (c : ParabolicCuspClass Γ) :
    cuspClassRegionAt Γ (1 / 4) c = (cuspClassRegion Γ c).val := by
  refine Quotient.inductionOn c ?_
  intro γ
  rfl

theorem cuspClassRegionAt_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (e : ℝ) (c : ParabolicCuspClass Γ) :
    cuspClassRegionAt Γ e c ∈ cuspRegions Γ e := by
  refine Quotient.inductionOn c ?_
  intro γ
  exact ⟨γ.val, γ.property, rfl⟩

theorem isOpen_cuspClassRegionAt (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (e : ℝ) (c : ParabolicCuspClass Γ) :
    IsOpen (cuspClassRegionAt Γ e c) := by
  refine Quotient.inductionOn c ?_
  intro γ
  exact isOpen_cuspRegion Γ e γ.val

theorem parabolicThinPart_eq_cuspClassRegions (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) :
    parabolicThinPart Γ e = ⋃ c : ParabolicCuspClass Γ, cuspClassRegionAt Γ e c := by
  rw [parabolicThinPart_eq_cuspRegions]
  ext p
  constructor
  · intro hp
    obtain ⟨s, hs, hp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨γ, hγ, rfl⟩ := hs
    exact Set.mem_iUnion.mpr ⟨Quotient.mk _ ⟨γ, hγ⟩, hp⟩
  · intro hp
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion₂.mpr ⟨_, cuspClassRegionAt_mem Γ e c, hc⟩

theorem cuspClassQuarterRegions_pairwiseDisjoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    Pairwise (fun c d : ParabolicCuspClass Γ =>
      Disjoint (cuspClassRegionAt Γ (1 / 4) c) (cuspClassRegionAt Γ (1 / 4) d)) := by
  intro c d hcd
  apply cuspRegions_pairwiseDisjoint Γ (1 / 4) (by norm_num)
    (cuspClassRegionAt_mem Γ _ c) (cuspClassRegionAt_mem Γ _ d)
  intro heq
  apply hcd
  apply cuspClassRegion_injective Γ
  apply Subtype.ext
  simpa only [cuspClassRegionAt_quarter] using heq

/-- Every closed deeper cusp lies strictly inside its original outer
quarter cusp. This is an actual ambient closure statement. -/
theorem closure_cuspClassRegionAt_subset_quarter (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : 0 < e)
    (hequarter : e < 1 / 4) (c : ParabolicCuspClass Γ) :
    closure (cuspClassRegionAt Γ e c) ⊆ cuspClassRegionAt Γ (1 / 4) c := by
  refine Quotient.inductionOn c ?_
  intro γ
  obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Γ γ.val γ.property
  change closure (cuspRegion Γ e γ.val) ⊆ cuspRegion Γ (1 / 4) γ.val
  rw [show closure (cuspRegion Γ e γ.val) = closedDisplacementImage Γ γ.val (2 * e) from
    closure_cuspRegion Γ γ.val P q hform hq e he]
  rintro p ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  change dist z ((γ.val : SL(2, ℝ)) • z) < 2 * (1 / 4)
  change dist z ((γ.val : SL(2, ℝ)) • z) ≤ 2 * e at hz
  linarith

/-- Every actual deeper cusp frontier is a genuine topological circle.
The homeomorphism uses the original cyclic quotient and its actual period. -/
theorem exists_cuspClassBoundary_circle (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : 0 < e)
    (hequarter : e < 1 / 4) (c : ParabolicCuspClass Γ) :
    ∃ q : ℝ, q ≠ 0 ∧ Nonempty (AddCircle q ≃ₜ frontier (cuspClassRegionAt Γ e c)) := by
  refine Quotient.inductionOn c ?_
  intro γ
  obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Γ γ.val γ.property
  have hfront := frontier_cuspRegion Γ γ.val γ.property P q hform hq e he hequarter
  have hemb := actualHorocycle_isClosedEmbedding Γ γ.val γ.property P q hform hq
    e he hequarter
  refine ⟨q, hq, ⟨hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfront.symm)⟩⟩

theorem cuspClassBoundaries_pairwiseDisjoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : 0 < e)
    (hequarter : e < 1 / 4) :
    Pairwise (fun c d : ParabolicCuspClass Γ =>
      Disjoint (frontier (cuspClassRegionAt Γ e c))
        (frontier (cuspClassRegionAt Γ e d))) := by
  intro c d hcd
  exact (cuspClassQuarterRegions_pairwiseDisjoint Γ hcd).mono
    (frontier_subset_closure.trans (closure_cuspClassRegionAt_subset_quarter Γ e he hequarter c))
    (frontier_subset_closure.trans (closure_cuspClassRegionAt_subset_quarter Γ e he hequarter d))

/-- Finite original area gives the full ambient frontier of the actual
deep thin part as a finite disjoint union of the genuine boundary circles. -/
theorem frontier_parabolicThinPart (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4) :
    frontier (parabolicThinPart Γ e) =
      ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ e c) := by
  let := finite_parabolicCuspClass Γ hf
  rw [(HyperbolicCompactCore.isOpen_parabolicThinPart Γ e).frontier_eq,
    parabolicThinPart_eq_cuspClassRegions, closure_iUnion_of_finite]
  ext p
  constructor
  · rintro ⟨hp, hnot⟩
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hp
    apply Set.mem_iUnion.mpr
    refine ⟨c, ?_⟩
    rw [(isOpen_cuspClassRegionAt Γ e c).frontier_eq]
    exact ⟨hc, fun hh => hnot (Set.mem_iUnion.mpr ⟨c, hh⟩)⟩
  · intro hp
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hp
    rw [(isOpen_cuspClassRegionAt Γ e c).frontier_eq] at hc
    refine ⟨Set.mem_iUnion.mpr ⟨c, hc.1⟩, ?_⟩
    intro hh
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hh
    by_cases hcd : c = d
    · exact hc.2 (hcd ▸ hd)
    · have hpC := closure_cuspClassRegionAt_subset_quarter Γ e he hequarter c hc.1
      have hpD := closure_cuspClassRegionAt_subset_quarter Γ e he hequarter d
        (subset_closure hd)
      exact Set.disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hcd) hpC hpD

/-- The deeper closed truncation is a subset of the original surface. -/
def deepParabolicTruncation (Γ : Subgroup SL(2, ℝ)) (e : ℝ) : Set (OrbitSurface Γ) :=
  (parabolicThinPart Γ e)ᶜ

/-- The actual deep truncation is compact. The extra strips needed to pass
from the old quarter truncation are genuine compact continuous cylinder
images, not assumed collars or assumed compact boundary data. -/
theorem isCompact_deepParabolicTruncation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (e : ℝ) (he : 0 < e) : IsCompact (deepParabolicTruncation Γ e) := by
  let := finite_parabolicCuspClass Γ hf
  have hstrips (c : ParabolicCuspClass Γ) :
      IsCompact (closure (cuspClassRegionAt Γ (1 / 4) c \ cuspClassRegionAt Γ e c)) := by
    refine Quotient.inductionOn c ?_
    intro γ
    obtain ⟨P, q, hq, hform⟩ := exists_nonzero_parabolic_frame Γ γ.val γ.property
    exact isCompact_closure_cuspRegion_sdiff Γ γ.val P q hform hq e (1 / 4) he (by norm_num)
  apply ((HyperbolicCompactCore.isCompact_parabolicTruncation Γ hf).union
    (isCompact_iUnion hstrips)).of_isClosed_subset
    (HyperbolicCompactCore.isOpen_parabolicThinPart Γ e).isClosed_compl
  intro p hp
  by_cases hquarter : p ∈ HyperbolicCompactCore.parabolicTruncation Γ
  · exact Or.inl hquarter
  · right
    have hpquarter : p ∈ parabolicThinPart Γ (1 / 4) := by
      simpa only [HyperbolicCompactCore.parabolicTruncation, mem_compl_iff, not_not] using hquarter
    rw [parabolicThinPart_eq_cuspClassRegions] at hpquarter
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hpquarter
    apply Set.mem_iUnion.mpr
    refine ⟨c, subset_closure ⟨hc, ?_⟩⟩
    intro hh
    apply hp
    rw [parabolicThinPart_eq_cuspClassRegions]
    exact Set.mem_iUnion.mpr ⟨c, hh⟩

/-- The normal one-eighth cut has genuine compact ambient truncation and
exactly the finite disjoint boundary circles indexed by the original classes. -/
theorem actual_eighth_truncation_boundary (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    IsCompact (deepParabolicTruncation Γ (1 / 8)) ∧
      frontier (deepParabolicTruncation Γ (1 / 8)) =
        ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ (1 / 8) c) := by
  refine ⟨isCompact_deepParabolicTruncation Γ hf (1 / 8) (by norm_num), ?_⟩
  rw [deepParabolicTruncation, frontier_compl]
  exact frontier_parabolicThinPart Γ hf (1 / 8) (by norm_num) (by norm_num)

end WP.Geometry.HyperbolicCusps

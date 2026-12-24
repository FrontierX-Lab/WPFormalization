import Papers.WP.Proof.Geometry.HyperbolicClassDisplacement
import Papers.WP.Proof.Geometry.ParabolicThinCoverage
import Papers.WP.Proof.Geometry.HyperbolicThickFiniteNet

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Metric Topology MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicCompactCore
open HyperbolicModel PrimitiveAxisBridge Axial Classification PrimitiveRoots
open HyperbolicCollar HyperbolicCusps HyperbolicMargulis ActualSurface

/-- Every actual hyperbolic small mover lies in the compact displacement
image of a genuinely short primitive class of the same original group. -/
theorem hyperbolic_small_mover_covered (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (z : ℍ)
    (hz : dist z ((γ : SL(2, ℝ)) • z) < 1 / 2) :
    ∃ c ∈ shortCoreClasses Γ hf,
      OrbitSurface.projection Γ z ∈ classDisplacementImage Γ c (1 / 2) := by
  obtain ⟨δ,m,hm,hprim,hδ,hroot,_⟩ := exists_primitive_root Γ γ hγ
  have hd := hyperbolic_displacement_le_pow δ hδ m hm z
  have hzδ : dist z ((δ : SL(2, ℝ)) • z) < 1 / 2 := by
    rw [hroot,Subgroup.coe_pow] at hz
    exact hd.trans_lt hz
  let u := primitiveAxis Γ δ hδ hprim
  let c := Classes.classOf Γ u
  refine ⟨c,?_,?_⟩
  · apply (mem_shortCoreClasses Γ hf c).mpr
    rw [show Classes.length Γ c = translationLength (δ : SL(2, ℝ)) by
      exact Classes.length_classOf Γ u]
    have hlength := (translationLength_le_displacement (δ : SL(2, ℝ)) z).trans_lt hzδ
    simpa only [epsilon,show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using hlength
  · change OrbitSurface.projection Γ z ∈ classDisplacementImage Γ (Classes.classOf Γ u) _
    rw [classDisplacementImage_classOf Γ u δ rfl]
    exact ⟨z,hzδ.le,rfl⟩

/-- A compact set covering all hyperbolic small-mover points, assembled from
the proved finite set of actual short classes, without a cocompact hypothesis. -/
def hyperbolicThinCompactCover (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    Set (OrbitSurface Γ) := ⋃ c ∈ shortCoreClasses Γ hf, classDisplacementImage Γ c (1 / 2)

theorem isCompact_hyperbolicThinCompactCover (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    IsCompact (hyperbolicThinCompactCover Γ hf) :=
  (shortCoreClasses Γ hf).isCompact_biUnion fun c _ => isCompact_classDisplacementImage Γ c _

theorem isOpen_parabolicThinPart (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) : IsOpen (parabolicThinPart Γ e) := by
  rw [parabolicThinPart_eq_cuspRegions]
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro hs
  obtain ⟨γ,_,rfl⟩ := hs
  exact isOpen_cuspRegion Γ e γ

/-- The actual surface with all standard parabolic thin cusp regions removed.
This is a closed subset of the original quotient, not a new surface carrier. -/
def parabolicTruncation (Γ : Subgroup SL(2, ℝ)) : Set (OrbitSurface Γ) :=
  (parabolicThinPart Γ (1 / 4))ᶜ

theorem parabolicTruncation_subset_compact_cover (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    parabolicTruncation Γ ⊆
      {p | Thick (quotientSurface Γ hf) p} ∪ hyperbolicThinCompactCover Γ hf := by
  intro p hp
  by_cases ht : Thick (quotientSurface Γ hf) p
  · exact Or.inl ht
  right
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  have hn : ¬ ∀ γ : Γ, γ ≠ 1 →
      2 * epsilon ≤ dist z ((γ : SL(2, ℝ)) • z) := by
    intro hh
    exact ht ((thick_projection_iff Γ hf z).mpr hh)
  push Not at hn
  obtain ⟨γ,hγne,hγsmall⟩ := hn
  have hsmall : dist z ((γ : SL(2, ℝ)) • z) < 1 / 2 := by
    simpa only [epsilon,show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using hγsmall
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ γ γ.property) with hh | hh
  · obtain ⟨c,hc,hp⟩ := hyperbolic_small_mover_covered Γ hf γ hh z hsmall
    exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨hc,hp⟩⟩
  · exfalso
    apply hp
    refine ⟨z,rfl,γ,hγne,hh.symm,?_⟩
    simpa only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] using hsmall

/-- A genuine compact truncation of every actual finite-area orbit surface:
the complement of its proved finite family of actual parabolic cusp regions
is compact. This does not yet assert a manifold-with-boundary classification. -/
theorem isCompact_parabolicTruncation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    IsCompact (parabolicTruncation Γ) :=
  ((isCompact_thick Γ hf).union (isCompact_hyperbolicThinCompactCover Γ hf)).of_isClosed_subset
    (isOpen_parabolicThinPart Γ (1 / 4)).isClosed_compl
    (parabolicTruncation_subset_compact_cover Γ hf)

/-- The removed set is exactly the independently constructed finite set
of actual cusp regions, retaining the original quarter threshold. -/
theorem parabolicTruncation_eq_finite_complement (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    parabolicTruncation Γ =
      (⋃ s ∈ finiteCuspRegions Γ hf (1 / 4) (by norm_num) (by norm_num), s)ᶜ := by
  unfold parabolicTruncation
  rw [parabolicThinPart_eq_finiteCuspRegions Γ hf (1 / 4) (by norm_num) (by norm_num)]

end WP.Geometry.HyperbolicCompactCore

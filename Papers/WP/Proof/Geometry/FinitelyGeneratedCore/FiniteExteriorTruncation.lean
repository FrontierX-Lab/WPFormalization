import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.ParabolicExteriorCore
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.TruncationCriterion
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

/-! The original cutoff follows from finitely many genuine compact or cyclic exterior lifts. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCompactCore

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (l : SL2Lift Γ) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- A same-cover exterior lift carries either a compact closure or one
real cyclic stabilizer with compact physical frontier in the corresponding quotient. -/
def HasCompactOrCyclicExteriorGeometry (U : Set ℍ) : Prop :=
  IsCompact U ∨ ∃ γ : l.group, γ ≠ 1 ∧
    Invariant (Subgroup.zpowers (γ : SL(2, ℝ))) U ∧
    IsCompact (frontier (imageDomain (Subgroup.zpowers (γ : SL(2, ℝ))) U))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology l.group] in
private theorem nonzero_frame_of_parabolic_cuff (γ : l.group)
    (hγ : γ ≠ 1) (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) :
    ∃ (P : SL(2, ℝ)) (q : ℝ), q ≠ 0 ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) := by
  obtain ⟨P,q,hform⟩ := exists_signed_unipotent_frame γ ht
  refine ⟨P,q,?_ ,hform⟩
  intro h
  let z := UpperHalfPlane.I
  apply hγ
  apply IsCancelSMul.eq_one_of_smul (x := P • z)
  change (γ : SL(2, ℝ)) • (P • z) = P • z
  have hConj : P * inFrame P γ = (γ : SL(2, ℝ)) * P := by
    simp only [inFrame]
    group
  rw [←mul_smul,←hConj,mul_smul,signed_unipotent_action _ _ hform,h,zero_vadd]

/-- Both cyclic geometries, and any compact exterior lift, contribute
only a compact set to the literal original parabolic cutoff. -/
theorem exterior_lift_truncated_core_image_isCompact
    (hnc : ¬ IsCyclic Γ) (o : ℍ) (U : Set ℍ) (hU : IsClosed U)
    (hOrbit : ∀ g : Γ, g • o ∉ U) (hCase : HasCompactOrCyclicExteriorGeometry Γ l U) :
    IsCompact (imageDomain l.group ((U ∩ coreDomain Γ) \
      (OrbitSurface.projection l.group ⁻¹' parabolicThinPart l.group (1 / 8)))) := by
  let T := OrbitSurface.projection l.group ⁻¹' parabolicThinPart l.group (1 / 8)
  let D := (U ∩ coreDomain Γ) \ T
  have hT : IsOpen T := (isOpen_parabolicThinPart l.group _).preimage
    (OrbitSurface.continuous_projection l.group)
  have hD : IsClosed D := (hU.inter (coreDomain_closed Γ)).sdiff hT
  rcases hCase with hUComp | ⟨γ,hγ,hI,hF⟩
  · exact (hUComp.of_isClosed_subset hD
      (fun _ hz => hz.1.1)).image (OrbitSurface.continuous_projection l.group)
  · let H := Subgroup.zpowers (γ : SL(2, ℝ))
    have hSub : H ≤ l.group := Subgroup.zpowers_le.mpr γ.property
    let : DiscreteTopology H := SubgroupLoops.discrete_of_le H l.group hSub
    let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group hSub
    let j := SubgroupLoops.inclusion H l.group hSub
    have hCoreInv : Invariant H (coreDomain Γ) :=
      fun η z hz => core_invariant Γ l ⟨η.val,hSub η.property⟩ z hz
    have hDI : Invariant H D := by
      intro η z hz
      refine ⟨⟨hI η z hz.1.1,hCoreInv η z hz.1.2⟩,?_⟩
      intro hZ
      apply hz.2
      let g : l.group := ⟨η.val,hSub η.property⟩
      change OrbitSurface.projection l.group (g • z) ∈ parabolicThinPart l.group (1 / 8) at hZ
      rwa [OrbitSurface.projection_smul l.group g z] at hZ
    have hEq : j '' imageDomain H D = imageDomain l.group D := by
      change j '' (OrbitSurface.projection H '' D) = OrbitSurface.projection l.group '' D
      rw [image_image]
      rfl
    have hComp : IsCompact (imageDomain H D) := by
      rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem l.group γ γ.property) with hh | hp
      · have hBig := hyperbolic_exterior_core_isCompact Γ l γ hh o U hU hI hOrbit hF
        exact hBig.of_isClosed_subset (imageDomain_closed H _ hDI hD) (image_mono sdiff_subset)
      · obtain ⟨P,q,hq,hForm⟩ := nonzero_frame_of_parabolic_cuff Γ l γ hγ hp.symm
        exact parabolic_exterior_truncated_core_isCompact Γ l γ hnc hγ hp.symm P q hq hForm
          o U hU hI hOrbit hF (1 / 8) (by norm_num)
    exact hEq ▸ hComp.image j.continuous

/-- A finite genuine exterior lift cover proves compactness of the frozen
cutoff in the original actual quotient. The covering compact pieces are
constructed from the exact hyperbolic and parabolic models. -/
theorem original_core_compact_truncation_of_finite_exterior_lifts
    (hnc : ¬ IsCyclic Γ) (o : ℍ) (K : Set (OrbitSurface l.group)) (hK : IsCompact K)
    {ι : Type*} [Finite ι] (U : ι → Set ℍ)
    (hU : ∀ i, IsClosed (U i))
    (hAvoid : ∀ i (g : Γ), g • o ∉ U i)
    (hLifts : ∀ i, HasCompactOrCyclicExteriorGeometry Γ l (U i))
    (hCover : Kᶜ ⊆ ⋃ i, OrbitSurface.projection l.group '' U i) :
    IsCompact (imageDomain l.group (coreDomain Γ) \ parabolicThinPart l.group (1 / 8)) := by
  let T := parabolicThinPart l.group (1 / 8)
  let D (i : ι) := (U i ∩ coreDomain Γ) \ (OrbitSurface.projection l.group ⁻¹' T)
  have hC : IsClosed (imageDomain l.group (coreDomain Γ) \ T) :=
    (imageDomain_closed l.group _ (core_invariant Γ l) (coreDomain_closed Γ)).sdiff
      (isOpen_parabolicThinPart l.group _)
  have hEach (i : ι) : IsCompact (imageDomain l.group (D i)) :=
    exterior_lift_truncated_core_image_isCompact Γ l hnc o (U i) (hU i) (hAvoid i) (hLifts i)
  refine (hK.union (isCompact_iUnion hEach)).of_isClosed_subset hC ?_
  intro x hx
  by_cases hKx : x ∈ K
  · exact Or.inl hKx
  · obtain ⟨i,z,hzi,hzP⟩ := mem_iUnion.mp (hCover hKx)
    have hPre : z ∈ OrbitSurface.projection l.group ⁻¹' imageDomain l.group (coreDomain Γ) := by
      change OrbitSurface.projection l.group z ∈ imageDomain l.group (coreDomain Γ)
      rw [hzP]
      exact hx.1
    have hzC : z ∈ coreDomain Γ := by
      rwa [preimage_imageDomain l.group _ (core_invariant Γ l)] at hPre
    have hzT : z ∉ OrbitSurface.projection l.group ⁻¹' T := by
      change OrbitSurface.projection l.group z ∉ T
      rw [hzP]
      exact hx.2
    exact Or.inr (mem_iUnion.mpr ⟨i,z,⟨⟨hzi,hzC⟩,hzT⟩,hzP⟩)

end WP.V5.Stage1.FGCore

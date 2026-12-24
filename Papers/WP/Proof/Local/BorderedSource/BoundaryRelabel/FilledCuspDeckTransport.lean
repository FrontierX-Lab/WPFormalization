import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspRelabelling
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift
import Papers.WP.Proof.Local.BorderedSource.ReferencePeripheralHomotopy
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CuspMeridianMonodromy
import Papers.WP.Proof.Geometry.HyperbolicLoopStraightening

/-! A homeomorphism of actual filled cusp surfaces transfers the original
primitive peripheral deck classes with their prescribed center permutation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.BorderedWP.TraceCoordinates (originalCuspCyclicChart originalCuspCyclicChart_mk)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Spectral.ActualCuspCountProof
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.V5.Task2.CriticalMoving.Joint (lift_action)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

/-- A loop contained in an actual filled cusp disk has a deck endpoint
conjugate to a power of its primitive parabolic generator. -/
theorem deck_conjugate_power_in_center_chart
    (a : primitiveParabolics Γ) (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval,ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (d : Γ) (hd : F 1 = (d : SL(2,ℝ)) • F 0)
    (hf : ∀ t, oldPoint Γ (f.map t) ∈ range (centerChart Γ (Quotient.mk _ a))) :
    ∃ (b : Γ) (n : ℤ), d = b * a.val ^ n * b⁻¹ := by
  let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) a
  let J := classDiskMap Γ fillCut fillCut_pos c
  let E := (classDiskMap_isOpenEmbedding Γ fillCut fillCut_pos fillCut_small c).isEmbedding.toHomeomorph
  have hRange (t : unitInterval) : f.map t ∈ range J := by
    have ht : f.map t ∈ oldPoint Γ ⁻¹' (centerChart Γ c '' univ) := by
      rw [image_univ]
      exact hf t
    rw [oldPoint_preimage_center_image Γ c univ] at ht
    obtain ⟨z,_,hz⟩ := ht
    exact ⟨z,hz⟩
  let w : C(unitInterval,PuncturedDisk fillRadius) :=
    ⟨fun t => E.symm ⟨f.map t,hRange t⟩,E.symm.continuous.comp (f.map.continuous.subtype_mk hRange)⟩
  have hw (t : unitInterval) : J (w t) = f.map t :=
    congrArg Subtype.val (E.apply_symm_apply ⟨f.map t,hRange t⟩)
  let h : ClosedLoop (PuncturedDisk fillRadius) :=
    ⟨w,congrArg E.symm (Subtype.ext f.closed)⟩
  let p := (cuspClassPrimitive Γ c).val
  let K := Subgroup.zpowers (p : SL(2,ℝ))
  have hK : K ≤ Γ := Subgroup.zpowers_le.mpr p.property
  letI : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  letI : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  let g := mapLoop (originalCuspCyclicChart Γ c) h
  obtain ⟨G,k,hG,hEnd⟩ := exists_deck_lift K g
  have hΓG : OrbitSurface.projection Γ ∘ G = f.map := by
    funext t
    change OrbitSurface.projection Γ (G t) = f.map t
    rw [← cuspInclusion_projection Γ p,show OrbitSurface.projection K (G t) =
      originalCuspCyclicChart Γ c (w t) from congrFun hG t]
    exact (originalCuspCyclicChart_mk Γ c (w t)).trans (hw t)
  let k' : Γ := ⟨k,hK k.property⟩
  have hEnd' : G 1 = (k' : SL(2,ℝ)) • G 0 := hEnd
  obtain ⟨b,hb⟩ := conjugate_of_freelyHomotopic Γ f f
    ⟨ContinuousMap.HomotopyWith.refl _ f.closed⟩ G F hΓG hF k' d hEnd' hd
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp k.property
  have hk : k' = p ^ n := Subtype.ext hn.symm
  have hp : Quotient.mk (parabolicCuspSetoid Γ) a =
      Quotient.mk (parabolicCuspSetoid Γ) (cuspClassPrimitive Γ c) :=
    (Quotient.out_eq c).symm
  obtain ⟨t,ht | ht⟩ := (parabolicCuspClass_eq_iff Γ a (cuspClassPrimitive Γ c)).mp hp
  · refine ⟨b*t,n,?_⟩
    rw [hb,hk,show p = t * a.val * t⁻¹ from ht,conj_zpow]
    group
  · refine ⟨b*t,-n,?_⟩
    rw [hb,hk,show p = t * a.val⁻¹ * t⁻¹ from ht,conj_zpow,inv_zpow,zpow_neg]
    group

/-- Passing a puncture to a prescribed puncture transports the actual
primitive meridian, up to its possible generator reversal. This statement
also allows different original groups on the two sides. -/
theorem lift_transports_filled_cusp_generator
    (H : FilledPoint Γ ≃ₜ FilledPoint Λ) (h : OrbitSurface Γ ≃ₜ OrbitSurface Λ)
    (hOld : ∀ y, H (oldPoint Γ y) = oldPoint Λ (h y))
    (F : ℍ ≃ₜ ℍ) (A : Γ ≃* Λ)
    (hF : ∀ z, OrbitSurface.projection Λ (F z) = h (OrbitSurface.projection Γ z))
    (hA : ∀ (g : Γ) (z : ℍ), F (g • z) = A g • F z)
    (a : primitiveParabolics Γ) (b : primitiveParabolics Λ)
    (hCenters : H (newPoint Γ (Quotient.mk _ a)) = newPoint Λ (Quotient.mk _ b)) :
    ∃ d : Λ, A a.val = d * b.val * d⁻¹ ∨ A a.val = d * b.val⁻¹ * d⁻¹ := by
  let C := range (centerChart Λ (Quotient.mk (parabolicCuspSetoid Λ) b))
  let U := H ⁻¹' C
  have hU : IsOpen U := (centerChart_isOpenEmbedding Λ _).isOpen_range.preimage H.continuous
  have haU : newPoint Γ (Quotient.mk _ a) ∈ U := by
    change H (newPoint Γ (Quotient.mk _ a)) ∈ C
    rw [hCenters]
    exact (newPoint_mem_center_range Λ _ _).mpr rfl
  let x := UpperHalfPlane.I
  let p : Path x ((a.val : SL(2,ℝ)) • x) := PathConnectedSpace.somePath _ _
  let P : C(unitInterval,ℍ) := p.toContinuousMap
  have hEnd : P 1 = (a.val : SL(2,ℝ)) • P 0 := by
    change p 1 = (a.val : SL(2,ℝ)) • p 0
    rw [p.target,p.source]
  let f := SubgroupLoops.projectedLoop Γ P a.val hEnd
  obtain ⟨g,hg,hu⟩ := freelyHomotopic_in_original_cusp_neighborhood Γ f P rfl a.val hEnd a
    1 1 (by simp) U hU haU
  obtain ⟨G,hG,hGEnd⟩ := exists_lift_of_freelyHomotopic Γ f g hg P rfl a.val hEnd
  let g' := mapLoop ⟨h,h.continuous⟩ g
  let G' : C(unitInterval,ℍ) := (⟨F,F.continuous⟩ : C(ℍ,ℍ)).comp G
  have hG' : OrbitSurface.projection Λ ∘ G' = g'.map := by
    funext t
    change OrbitSurface.projection Λ (F (G t)) = h (g.map t)
    rw [hF,show OrbitSurface.projection Γ (G t) = g.map t from congrFun hG t]
  have hGEnd' : G' 1 = (A a.val : SL(2,ℝ)) • G' 0 := by
    change F (G 1) = (A a.val : SL(2,ℝ)) • F (G 0)
    rw [hGEnd]
    exact hA a.val (G 0)
  obtain ⟨d,n,hn⟩ := deck_conjugate_power_in_center_chart Λ b g' G' hG' (A a.val) hGEnd'
    (fun t => hOld (g.map t) ▸ hu t)
  have hNe : A a.val ≠ 1 := fun he => a.property.1 (A.injective (he.trans A.map_one.symm))
  have hPrim (d : Λ) (k : ℕ) (hk : 2 ≤ k) : d ^ k ≠ A a.val := by
    intro he
    apply a.property.2.2 (A.symm d) k hk
    rw [← map_pow,he,A.symm_apply_apply]
  have hConj : A a.val = (d * b.val * d⁻¹)^n :=
    hn.trans (map_zpow (MulAut.conj d) b.val n)
  rcases primitive_zpow_exponent (d * b.val * d⁻¹) (A a.val) hNe hPrim n hConj with hn' | hn'
  · exact ⟨d,Or.inl (by simpa only [hn',zpow_one] using hn)⟩
  · exact ⟨d,Or.inr (by simpa only [hn',zpow_neg_one] using hn)⟩

#print axioms deck_conjugate_power_in_center_chart
#print axioms lift_transports_filled_cusp_generator

end WP.V5.Local.BorderedSource

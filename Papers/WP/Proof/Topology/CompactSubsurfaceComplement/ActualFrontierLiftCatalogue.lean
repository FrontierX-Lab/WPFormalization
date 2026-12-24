import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualLiftedJordanDisk
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualLiftedLineExterior
import Papers.WP.Proof.Geometry.HyperbolicLoopStraightening
import Papers.WP.Proof.Geometry.ActualRelativeExterior.Closure

/-! The original boundary catalogue lifts to actual compact or complete
periodic frontier components, with local coverage retained on each lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Stage1.SubsurfaceCandidate WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FreeLoops
open WP.Topology.PeriodicPathLift WP.Topology.SimpleLoopPrimitive

/-- Every indexed original frontier circle, with its literal once-around
parametrization, has a genuine chosen exterior lift and touches that lift
from its entire actual local outside side. -/
theorem actual_indexed_frontier_has_exterior_lift_with_disk_injectivity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hNC : ¬ IsCyclic Γ)
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Space Γ C)) x))
    {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ frontier U) (i : Fin k) :
    let π := OrbitSurface.projection Γ
    let W := π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
    ∃ z ∈ Wᶜ, ∃ L : Set ℍ, let V := connectedComponentIn Wᶜ z
      closure V \ V = L ∧ π '' L = (Subtype.val : Space Γ C → OrbitSurface Γ) '' indexedCircle e i ∧
      (∀ p ∈ L, ∃ O : Set ℍ, IsOpen O ∧ p ∈ O ∧ O \ W ⊆ V) ∧
      ((RelativeDisk V L ∧ IsCompact (closure V) ∧ closure V ⊆ C ∧ InjOn π L) ∨
        ∃ (F : C(unitInterval, ℍ)) (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0),
          γ ≠ 1 ∧ (∀ t, π (F t) = (e (i, Quot.mk loopCircleEndpoint t)).val.val) ∧
          L = range (wholeLift Γ F γ hEnd) ∧ IsOpen V ∧
          MulAction.stabilizer Γ V = Subgroup.zpowers γ) := by
  dsimp only
  let π := OrbitSurface.projection Γ
  let W := π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
  let q : C(Space Γ C, OrbitSurface Γ) := ⟨Subtype.val,continuous_subtype_val⟩
  let f := mapLoop q (boundaryCircleLoop e i)
  have hf (t : unitInterval) : f.map t = (e (i, Quot.mk loopCircleEndpoint t)).val.val := rfl
  have hTrace : f.trace = (Subtype.val : Space Γ C → OrbitSurface Γ) '' indexedCircle e i := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      rw [hf t]
      exact ⟨(e (i,Quot.mk loopCircleEndpoint t)).val,⟨_,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      obtain ⟨s,rfl⟩ := Quot.exists_rep t
      exact ⟨s,rfl⟩
  obtain ⟨F,γ,hF,hEnd⟩ := exists_deck_lift Γ f
  have hF' (t : unitInterval) : π (F t) = (e (i, Quot.mk loopCircleEndpoint t)).val.val :=
    (congrFun hF t).trans (hf t)
  by_cases hγ : γ = 1
  · let g : ClosedLoop ℍ := ⟨F, by rw [hEnd,hγ,Subgroup.coe_one,one_smul]⟩
    have hLift (t : LoopCircle) : π (g.circleMap t) = (e (i,t)).val.val := by
      obtain ⟨s,rfl⟩ := Quot.exists_rep t
      exact hF' s
    obtain ⟨z,hz,hDisk,hC,_,hVC,hNear⟩ :=
      actual_lifted_frontier_circle_cuts_off_disk_with_local_side Γ hNC C hInv hClosed hConv
        U hU hIn x hπ e i g.circleMap hLift
    have hL : π '' range g.circleMap = f.trace := by
      ext a
      constructor
      · rintro ⟨_,⟨t,rfl⟩,rfl⟩
        obtain ⟨s,rfl⟩ := Quot.exists_rep t
        exact ⟨s,(hf s).trans (hLift _).symm⟩
      · rintro ⟨s,rfl⟩
        exact ⟨g.circleMap (Quot.mk loopCircleEndpoint s),mem_range_self _,(hLift _).trans (hf s).symm⟩
    have hInj : InjOn π (range g.circleMap) := by
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
      have he' : (e (i,a)).val.val = (e (i,b)).val.val := (hLift a).symm.trans (he.trans (hLift b))
      have hab : a = b := congrArg Prod.snd (e.injective (Subtype.ext (Subtype.ext he')))
      exact congrArg g.circleMap hab
    exact ⟨z,hz,range g.circleMap,WP.V5.Stage1.RelativeIncidence.relativeDisk_attachment hDisk,
      hL.trans hTrace,hNear,Or.inl ⟨hDisk,hC,hVC,hInj⟩⟩
  · obtain ⟨z,hz,hAttach,hOpen,hStab,hNear⟩ :=
      actual_lifted_frontier_line_cuts_off_cyclic_exterior Γ C hInv hClosed hConv
        U hU hIn x hπ e i F γ hγ hEnd hF'
    have hL : π '' range (wholeLift Γ F γ hEnd) = f.trace := by
      rw [←range_comp]
      change range (π ∘ periodicExtension (deckHomeomorph Γ γ) F hEnd) = _
      exact (periodicExtension_projected_range (deckHomeomorph Γ γ) F hEnd π
        (OrbitSurface.projection_smul Γ γ)).trans (congrArg range hF)
    exact ⟨z,hz,range (wholeLift Γ F γ hEnd),hAttach,hL.trans hTrace,hNear,
      Or.inr ⟨F,γ,hEnd,hγ,hF',rfl,hOpen,hStab⟩⟩

/-- The original selected lift and its local side, forgetting the
extra compact projected-frontier injectivity field. -/
theorem actual_indexed_frontier_has_exterior_lift
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hNC : ¬ IsCyclic Γ)
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Space Γ C)) x))
    {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ frontier U) (i : Fin k) :
    let π := OrbitSurface.projection Γ
    let W := π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
    ∃ z ∈ Wᶜ, ∃ L : Set ℍ, let V := connectedComponentIn Wᶜ z
      closure V \ V = L ∧ π '' L = (Subtype.val : Space Γ C → OrbitSurface Γ) '' indexedCircle e i ∧
      (∀ p ∈ L, ∃ O : Set ℍ, IsOpen O ∧ p ∈ O ∧ O \ W ⊆ V) ∧
      ((RelativeDisk V L ∧ IsCompact (closure V) ∧ closure V ⊆ C) ∨
        ∃ (F : C(unitInterval, ℍ)) (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0),
          γ ≠ 1 ∧ (∀ t, π (F t) = (e (i, Quot.mk loopCircleEndpoint t)).val.val) ∧
          L = range (wholeLift Γ F γ hEnd) ∧ IsOpen V ∧
          MulAction.stabilizer Γ V = Subgroup.zpowers γ) := by
  obtain ⟨z,hz,L,hL,hTrace,hNear,hCases⟩ :=
    actual_indexed_frontier_has_exterior_lift_with_disk_injectivity Γ hNC C hInv hClosed hConv
      U hU hIn x hπ e i
  exact ⟨z,hz,L,hL,hTrace,hNear,hCases.imp (fun h => ⟨h.1,h.2.1,h.2.2.1⟩) id⟩

/-- Every point in the original full lifted frontier has the local
outside side of the actual lift of its own original frontier index. -/
theorem actual_full_lift_frontier_locally_adjacent
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hNC : ¬ IsCyclic Γ)
    (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C) (hConv : GeodesicallyConvex C)
    (U : Set (Space Γ C)) [PathConnectedSpace U] (hU : closure (interior U) = U)
    (hIn : U ⊆ surfaceInterior Γ C) (x : U)
    (hπ : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Space Γ C)) x))
    {k : ℕ} (e : (Fin k × LoopCircle) ≃ₜ frontier U) :
    let π := OrbitSurface.projection Γ
    let W := π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)
    ∀ a ∈ frontier W, ∃ b ∈ Wᶜ, ∃ O : Set ℍ, IsOpen O ∧ a ∈ O ∧
      O \ W ⊆ connectedComponentIn Wᶜ b := by
  dsimp only
  let π := OrbitSurface.projection Γ
  let K := (Subtype.val : Space Γ C → OrbitSurface Γ) '' U
  let W := π ⁻¹' K
  have hFront : frontier W = π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' frontier U) := by
    change frontier (π ⁻¹' ((Subtype.val : Space Γ C → OrbitSurface Γ) '' U)) = _
    rw [←(OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection Γ),
      frontier_image_of_closed_interior_carrier (imageDomain_closed Γ C hInv hClosed) U hIn]
  intro a ha
  have ha' : a ∈ frontier W := ha
  rw [hFront] at ha'
  obtain ⟨p,hp,hpa⟩ := ha'
  obtain ⟨⟨i,t⟩,ht⟩ := e.surjective ⟨p,hp⟩
  obtain ⟨z,hz,L,_,hL,hNear,_⟩ := actual_indexed_frontier_has_exterior_lift Γ hNC C hInv hClosed
    hConv U hU hIn x hπ e i
  have hπa : π a ∈ π '' L := by
    rw [hL]
    exact ⟨p,⟨t,congrArg Subtype.val ht⟩,hpa⟩
  obtain ⟨a₀,ha₀,hproj⟩ := hπa
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ a₀ a).mp hproj
  let H : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
  have hH : H '' W = W := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change OrbitSurface.projection Γ (g • q) ∈ K
      rwa [OrbitSurface.projection_smul]
    · intro hp
      refine ⟨g⁻¹ • p,?_,smul_inv_smul g p⟩
      change OrbitSurface.projection Γ (g⁻¹ • p) ∈ K
      rwa [OrbitSurface.projection_smul]
  have hHc : H '' Wᶜ = Wᶜ := by rw [H.image_compl,hH]
  have hzH : H z ∈ Wᶜ := hHc ▸ mem_image_of_mem H hz
  obtain ⟨O,hO,haO,hSub⟩ := hNear a₀ ha₀
  refine ⟨H z,hzH,H '' O,H.isOpenMap _ hO,⟨a₀,haO,hg⟩,?_⟩
  have hImage : H '' connectedComponentIn Wᶜ z = connectedComponentIn Wᶜ (H z) := by
    rw [H.image_connectedComponentIn hz,hHc]
  have hInc : H '' (O \ W) ⊆ H '' connectedComponentIn Wᶜ z := image_mono hSub
  rw [image_sdiff H.injective,hH,hImage] at hInc
  exact hInc

end WP.V5.Stage1.SupportRelativeCandidate

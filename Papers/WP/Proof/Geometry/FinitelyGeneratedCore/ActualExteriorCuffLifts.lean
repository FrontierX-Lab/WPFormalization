import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.ExteriorComponentAdjacency
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CompactJordanExterior
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.PeriodicExteriorStabilizer
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.FiniteExteriorTruncation
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding

/-! Genuine exterior lifts assigned to physical simple boundary cuffs. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.ShortLoopStraighteningGeometry WP.Topology.PeriodicPathLift
open WP.Topology.SimpleLoopPrimitive
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem proper_line_cuts_off_homeomorphic_exterior
    {X : Type*} [TopologicalSpace X] (e : X ≃ₜ ℂ)
    (A : Set X) (hA : closure (interior A) = A) (hI : IsPreconnected (interior A))
    (f : ℝ → X) (hf : IsClosedEmbedding f) (o : X) (ho : o ∉ range f)
    (hF : range f ⊆ frontier A) :
    ∃ x ∈ Aᶜ, frontier (connectedComponentIn Aᶜ x) = range f := by
  have hA' : closure (interior (e '' A)) = e '' A := by
    rw [←e.image_interior,←e.image_closure,hA]
  have hI' : IsPreconnected (interior (e '' A)) := by
    rw [←e.image_interior]
    exact hI.image _ e.continuous.continuousOn
  have hRange : range (e ∘ f) = e '' range f := by rw [range_comp]
  have hF' : range (e ∘ f) ⊆ frontier (e '' A) := by
    rw [hRange,←e.image_frontier]
    exact image_mono hF
  have ho' : e o ∉ range (e ∘ f) := by
    rw [hRange]
    rintro ⟨x,hx,h⟩
    exact ho (e.injective h ▸ hx)
  obtain ⟨y,hy,hY⟩ := proper_line_cuts_off_full_exterior (e '' A) hA' hI'
    (e ∘ f) (e.isClosedEmbedding.comp hf) (e o) ho' hF'
  let x := e.symm y
  have hEx : e x = y := e.apply_symm_apply y
  have hx : x ∈ Aᶜ := by
    intro hx
    exact hy ⟨x,hx,hEx⟩
  refine ⟨x,hx,e.injective.image_injective ?_⟩
  rw [e.image_frontier,e.image_connectedComponentIn hx,e.image_compl,hEx,hY,hRange]

/-- A genuine exterior component and its closure have the same frontier
when its entire frontier is on the true carrier boundary. -/
private theorem regular_closed_exterior_frontier {X : Type*} [TopologicalSpace X]
    (A U : Set X) (hA : closure (interior A) = A) (hU : IsOpen U)
    (hOutside : U ⊆ Aᶜ) (hBoundary : frontier U ⊆ A) :
    frontier (closure U) = frontier U := by
  have hInt : interior (closure U) = U := by
    apply le_antisymm _ (interior_maximal subset_closure hU)
    intro x hx
    by_contra h
    have hF : x ∈ frontier U :=
      ⟨interior_subset hx,fun h' => h (interior_subset h')⟩
    have hCl : closure U ⊆ (interior A)ᶜ :=
      closure_minimal (hOutside.trans (compl_subset_compl.mpr interior_subset))
        isOpen_interior.isClosed_compl
    have hX := interior_mono hCl hx
    rw [interior_compl,hA] at hX
    exact hX (hBoundary hF)
  rw [isClosed_closure.frontier_eq,hInt,hU.frontier_eq]

variable (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]

private theorem upstairs_carrier_not_compact (K : Set (OrbitSurface D)) (o : ℍ)
    (ho : OrbitSurface.projection D o ∈ K) (γ : D) (hγ : γ ≠ 1) :
    ¬ IsCompact (OrbitSurface.projection D ⁻¹' K) := by
  intro hComp
  obtain ⟨R,hR⟩ := hComp.isBounded.subset_closedBall o
  have hFin : (univ : Set D).Finite := by
    apply (finite_bounded_deck_displacement D o R).subset
    intro g _
    have h : g • o ∈ OrbitSurface.projection D ⁻¹' K := by
      change OrbitSurface.projection D (g • o) ∈ K
      rwa [OrbitSurface.projection_smul]
    have hD : dist (g • o) o ≤ R := hR h
    change dist o (g • o) ≤ R
    rwa [dist_comm]
  let : Finite D := Set.finite_univ_iff.mp hFin
  exact actual_deck_has_infinite_order D γ hγ (isOfFinOrder_of_finite γ)

private theorem upstairs_carrier_chart_at_frontier
    (K : Set (OrbitSurface D))
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph (OrbitSurface D) ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im)
    (z : ℍ) (hz : z ∈ frontier (OrbitSurface.projection D ⁻¹' K)) :
    ∃ E : OpenPartialHomeomorph ℍ ℂ, z ∈ E.source ∧ E z = 0 ∧
      ∀ t ∈ E.source, t ∈ OrbitSurface.projection D ⁻¹' K ↔ 0 ≤ (E t).im := by
  rw [← (OrbitSurface.isOpenQuotientMap_projection D).isOpenMap.preimage_frontier_eq_frontier_preimage
    (OrbitSurface.continuous_projection D)] at hz
  obtain ⟨e,heS,he0,heK⟩ := hCharts (OrbitSurface.projection D z) hz
  exact preimage_carrier_halfplane_chart D K z e heS he0 heK

/-- The original exterior lift is preserved by the cuff transformation
when its physical frontier has that full periodic lift. -/
theorem actual_periodic_cuff_preserves_exterior
    (K : Set (OrbitSurface D))
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph (OrbitSurface D) ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im)
    (F : C(unitInterval,ℍ)) (γ : D) (hγ : F 1 = (γ : SL(2,ℝ)) • F 0) (x : ℍ)
    (hx : x ∈ (OrbitSurface.projection D ⁻¹' K)ᶜ)
    (hF : range (wholeLift D F γ hγ) ⊆ frontier (OrbitSurface.projection D ⁻¹' K))
    (hFront : frontier (connectedComponentIn (OrbitSurface.projection D ⁻¹' K)ᶜ x) =
      range (wholeLift D F γ hγ)) :
    γ • connectedComponentIn (OrbitSurface.projection D ⁻¹' K)ᶜ x =
      connectedComponentIn (OrbitSurface.projection D ⁻¹' K)ᶜ x := by
  let A := OrbitSurface.projection D ⁻¹' K
  let U := connectedComponentIn Aᶜ x
  let S := range (wholeLift D F γ hγ)
  let M : ℍ ≃ₜ ℍ := Homeomorph.smul (γ : SL(2,ℝ))
  have hA : M '' A = A := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change OrbitSurface.projection D (γ • w) ∈ K
      rwa [OrbitSurface.projection_smul]
    · intro hz
      refine ⟨γ⁻¹ • z,?_ ,?_⟩
      · change OrbitSurface.projection D (γ⁻¹ • z) ∈ K
        rwa [OrbitSurface.projection_smul]
      · exact smul_inv_smul γ z
  have hS : M '' S = S := by
    ext z
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t+1,wholeLift_add_one D F γ hγ t⟩
    · rintro ⟨t,rfl⟩
      refine ⟨wholeLift D F γ hγ (t-1),mem_range_self _,?_⟩
      change (γ : SL(2,ℝ)) • wholeLift D F γ hγ (t-1) = wholeLift D F γ hγ t
      rw [←wholeLift_add_one D F γ hγ (t-1),sub_add_cancel]
  have hP : M '' U = connectedComponentIn Aᶜ (M x) := by
    rw [M.image_connectedComponentIn hx,M.image_compl,hA]
  let z := wholeLift D F γ hγ 0
  have hzS : z ∈ S := mem_range_self 0
  have hzA : z ∈ frontier A := hF hzS
  obtain ⟨e,he,h0,hK⟩ := upstairs_carrier_chart_at_frontier D K hCharts z hzA
  have hzU : z ∈ closure U := frontier_subset_closure (hFront.symm ▸ hzS)
  have hzMU : z ∈ closure (connectedComponentIn Aᶜ (M x)) := by
    rw [←hP]
    apply frontier_subset_closure
    rw [←M.image_frontier,hFront,hS]
    exact hzS
  have hEq := exterior_component_eq_of_shared_contact hzMU hzU e he h0 hK
  exact hP.trans hEq

omit [DiscreteTopology D] [IsCancelSMul D ℍ] in
/-- The original physical frontier in the real cuff quotient is the compact image
of one literal period of the lifted boundary. -/
theorem cyclic_exterior_periodic_frontier_isCompact
    (F : C(unitInterval, ℍ)) (γ : D) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (U : Set ℍ) (hInv : Invariant (Subgroup.zpowers (γ : SL(2, ℝ))) U)
    (hFront : frontier U = range (wholeLift D F γ hγ)) :
    IsCompact (frontier (imageDomain (Subgroup.zpowers (γ : SL(2, ℝ))) U)) := by
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let π := OrbitSurface.projection H
  have hImage : frontier (imageDomain H U) = π '' frontier U := by
    rw [←preimage_frontier H U hInv]
    exact (image_preimage_eq _ (OrbitSurface.projection_surjective H)).symm
  have hGen : ∀ x : ℍ, π ((deckHomeomorph D γ) x) = π x :=
    OrbitSurface.projection_smul H ⟨γ.val,Subgroup.mem_zpowers _⟩
  have hPeriod : π '' range (wholeLift D F γ hγ) = range (π ∘ F) := by
    rw [←range_comp]
    exact periodicExtension_projected_range _ _ _ _ hGen
  rw [hImage,hFront,hPeriod]
  exact isCompact_range ((OrbitSurface.continuous_projection H).comp F.continuous)

open WP.Topology.SimpleLoopPrimitive
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- Every genuine simple boundary cuff of the compact original carrier
gives a literal adjacent exterior lift, with compact disk closure or
the actual cyclic metric and compact frontier of the cuff quotient. -/
theorem original_simple_cuff_gives_exterior_lift
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hnc : ¬IsCyclic Γ)
    (K : Set (OrbitSurface l.group)) (hK : IsClosed K)
    (hReg : closure (interior K) = K)
    (hI : IsPreconnected (OrbitSurface.projection l.group ⁻¹' interior K))
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph (OrbitSurface l.group) ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im)
    (o : ℍ) (ho : OrbitSurface.projection l.group o ∈ interior K)
    (f : ClosedLoop (OrbitSurface l.group)) (hf : f.Simple) (hfB : f.trace ⊆ frontier K) :
    ∃ x ∈ (OrbitSurface.projection l.group ⁻¹' K)ᶜ,
      let V := connectedComponentIn (OrbitSurface.projection l.group ⁻¹' K)ᶜ x
      f.trace ⊆ OrbitSurface.projection l.group '' frontier V ∧
        HasCompactOrCyclicExteriorGeometry Γ l (closure V) := by
  let D := l.group
  let π := OrbitSurface.projection D
  let A := π ⁻¹' K
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let E₀ := planeCoordinates.trans Complex.equivRealProdCLM.symm.toHomeomorph
  let hOpen := (OrbitSurface.isOpenQuotientMap_projection D).isOpenMap
  let hCont := OrbitSurface.continuous_projection D
  have hAF : frontier A = π ⁻¹' frontier K :=
    (hOpen.preimage_frontier_eq_frontier_preimage hCont K).symm
  have hAI : interior A = π ⁻¹' interior K :=
    (hOpen.preimage_interior_eq_interior_preimage hCont K).symm
  have hAIc : IsPreconnected (interior A) := hAI.symm ▸ hI
  have hoA : o ∈ interior A := hAI.symm ▸ ho
  have hAR : closure (interior A) = A := by
    rw [hAI,←hOpen.preimage_closure_eq_closure_preimage hCont,hReg]
  have hAC : IsClosed A := hK.preimage hCont
  have hncD : ¬IsCyclic D := fun h => hnc (l.equivalence.isCyclic.mp h)
  have hElt : ∃ γ : D, γ ≠ 1 := by
    by_contra! h
    apply hncD
    let : Subsingleton D := ⟨fun x y => (h x).trans (h y).symm⟩
    infer_instance
  obtain ⟨δ,hδ⟩ := hElt
  have hNC : ¬IsCompact A := upstairs_carrier_not_compact D K o (interior_subset ho) δ hδ
  obtain ⟨F,γ,hF,hγ⟩ := exists_deck_lift D f
  have hMap (t : unitInterval) : π (F t) = f.map t := congrFun hF t
  by_cases hOne : γ = 1
  · let g : ClosedLoop ℍ := ⟨F,by rw [hγ,hOne,Subgroup.coe_one,one_smul]⟩
    have hSimple : g.Simple := fun s hs t ht he =>
      hf hs ht ((hMap s).symm.trans ((congrArg π he).trans (hMap t)))
    let p : C(sphere (0 : ℂ) 1,ℂ) := ⟨E₀ ∘ sphereMap g,
      E₀.continuous.comp (sphereMap g).continuous⟩
    obtain ⟨E,hE⟩ := WP.Topology.PlanarJordan.extend_circle p
      (E₀.injective.comp (sphereMap_injective g hSimple))
    let e := E.trans E₀.symm
    have he (z : sphere (0 : ℂ) 1) : e z.val = sphereMap g z := by
      change E₀.symm (E z.val) = _
      rw [hE]
      exact E₀.symm_apply_apply _
    have hERange : e '' sphere (0 : ℂ) 1 = range (sphereMap g) := by
      ext w
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,hz⟩,(he ⟨z,hz⟩).symm⟩
      · rintro ⟨z,rfl⟩
        exact ⟨z.val,z.property,he z⟩
    have hSphere : range (sphereMap g) = range F := by
      change range (g.circleMap ∘ circleDomain.symm) = range F
      rw [Function.Surjective.range_comp circleDomain.symm.surjective]
      ext p
      constructor
      · rintro ⟨a,rfl⟩
        induction a using Quot.ind with
        | _ t => exact mem_range_self t
      · rintro ⟨t,rfl⟩
        exact ⟨Quot.mk loopCircleEndpoint t,rfl⟩
    have hEFront : e '' sphere (0 : ℂ) 1 ⊆ frontier A := by
      rw [hERange,hSphere,hAF]
      rintro _ ⟨t,rfl⟩
      change π (F t) ∈ frontier K
      rw [hMap]
      exact hfB (mem_range_self _)
    obtain ⟨x,hx,hFront,hComp⟩ :=
      jordan_circle_cuts_off_compact_exterior A hAR hAIc hNC e hEFront
    refine ⟨x,hx,?_ ,Or.inl hComp⟩
    rw [hFront,hERange,hSphere,←range_comp,hF]
    exact subset_rfl
  · let G := wholeLift D F γ hγ
    have hEmb : IsClosedEmbedding G := actual_essential_cuff_lift_is_embedded D f hf F hMap γ hOne hγ
    have hProj : π '' range G = f.trace := by
      rw [←range_comp]
      exact wholeLift_projected_trace D f F hMap γ hγ
    have hS : range G ⊆ frontier A := by
      rw [hAF]
      intro p hp
      exact hfB (hProj ▸ mem_image_of_mem π hp)
    have hNo : o ∉ range G := fun h => disjoint_interior_frontier.le_bot ⟨hoA,hS h⟩
    obtain ⟨x,hx,hB⟩ :=
      proper_line_cuts_off_homeomorphic_exterior E₀ A hAR hAIc G hEmb o hNo hS
    let V := connectedComponentIn Aᶜ x
    have hVOpen : IsOpen V := hAC.isOpen_compl.connectedComponentIn
    have hVFront : frontier (closure V) = range G := by
      rw [regular_closed_exterior_frontier A V hAR hVOpen (connectedComponentIn_subset _ _)
        (hB.symm ▸ hS.trans hAC.frontier_subset), hB]
    have hVγ : γ • V = V := actual_periodic_cuff_preserves_exterior D K hCharts F γ hγ x hx hS hB
    have hStab : γ ∈ MulAction.stabilizer D V := hVγ
    let H := Subgroup.zpowers (γ : SL(2,ℝ))
    have hInv : Invariant H (closure V) := by
      intro η z hz
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp η.property
      have hVn : (γ^n) • V = V := (MulAction.stabilizer D V).zpow_mem hStab n
      let M : ℍ ≃ₜ ℍ := Homeomorph.smul ((γ : SL(2,ℝ))^n)
      have hCl : M '' closure V = closure V := by
        rw [M.image_closure]
        change closure ((γ^n) • V) = closure V
        rw [hVn]
      have hη : (η : SL(2,ℝ)) = (γ : SL(2,ℝ))^n := hn.symm
      change (η : SL(2,ℝ)) • z ∈ closure V
      rw [hη]
      exact hCl ▸ mem_image_of_mem M hz
    have hComp := cyclic_exterior_periodic_frontier_isCompact D F γ hγ (closure V) hInv hVFront
    refine ⟨x,hx,?_ ,Or.inr ⟨γ,hOne,hInv,hComp⟩⟩
    rw [hB,hProj]

end WP.V5.Stage1.FGCore

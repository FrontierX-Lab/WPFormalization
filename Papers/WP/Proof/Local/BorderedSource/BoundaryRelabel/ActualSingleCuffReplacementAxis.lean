import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffSeamChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourPunctureWinding
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ConvexSeamStraightening

/-! The alternate curve in the actual four-ended chamber straightens
to an original simple primitive axis, still in the same chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.Topology.FreePuncturedWinding
open WP.Topology.PlanarJordanBridge (circleParam)
open WP.Topology.SimpleLoopPrimitive (mapLoop mapLoop_eq_of_pointwise)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j
local notation "cAt" e:max => (η).symm (parent (vAt (e,0)))
local notation "zAt" e:max => lift Δ K (cAt e)
local notation "W" e:max => componentImage Δ K (cAt e)
local notation "cuffLoop" e:max => Classes.trace Δ (κ e)
local notation "shore" e:max b:max =>
  (Subtype.val ⁻¹' closure (ambientComponentImage Δ F (lift Δ F (sideVertex Δ κ hi hs hd (e,b)))) :
    Set (W e))

/-- Opening one true cuff of two different pairs of pants yields a simple
primitive replacement in its actual open coarse component. Its actual
geodesic trace still crosses this specified original cuff. -/
theorem actual_ordered_cuff_replacement_from_seam_chart
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (A : (W e) ≃ₜ fourEndedUnitPlane)
    (hA : ∀ p : W e, p.val ∈ cuffLoop e ↔ ‖(A p).val‖ = 1) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (a : PrimitiveAxis (DeckGroup Δ) univ),
      f.Simple ∧ f.trace ⊆ (W e) ∧
      f.FreelyHomotopic (primitiveLoop Δ a) ∧ (primitiveLoop Δ a).Simple ∧
      (primitiveLoop Δ a).trace ⊆ (W e) ∧
      ((primitiveLoop Δ a).trace ∩ cuffLoop e).Nonempty ∧
      (¬ (primitiveLoop Δ a).trace ⊆ cuffLoop e) ∧
      (∃ p q : OrbitSurface Δ, p ≠ q ∧ f.trace ∩ cuffLoop e = {p,q}) ∧
      ∃ E : ℂ ≃ₜ ℂ,
        (∀ t : unitInterval, ∃ ht : (primitiveLoop Δ a).map t ∈ W e,
          E (circleParam (t : ℝ)).val =
            (unitFourPuncturePlaneHomeomorph (A ⟨(primitiveLoop Δ a).map t,ht⟩)).val) ∧
        ‖E.symm 0‖ < 1 ∧ ‖E.symm 1‖ < 1 ∧ 1 < ‖E.symm (-1)‖ := by
  let z := zAt e
  have hz : z ∈ cutOpen Δ K := lift_mem Δ K (cAt e)
  let Γ := pieceGroup Δ K z
  let U := cutComponent Δ K z
  let C := pieceDomain Δ K z
  let Q := componentOrbitImage Δ K z
  let J : Q ≃ₜ (W e) := componentOrbitHomeomorph Δ K z
  let B := (J.trans A).trans unitFourPuncturePlaneHomeomorph
  have hB (p : Q) : (J p).val ∈ cuffLoop e ↔ (B p).val ∈ leftFourPunctureCircle :=
    (hA (J p)).trans (unitFourPuncturePlaneHomeomorph_seam (A (J p)))
  let S : Set fourPuncturePlane := Subtype.val ⁻¹' leftFourPunctureCircle
  let T : Set Q := B ⁻¹' S
  have hT : IsCompact T := by
    rw [show T = B.symm '' S from (B.toEquiv.image_symm_eq_preimage S).symm]
    exact (four_puncture_left_seam_compact).image B.symm.continuous
  have hProper : ∃ p : Q, p ∉ T := by
    obtain ⟨x,hx⟩ := four_puncture_left_seam_proper
    refine ⟨B.symm x,?_⟩
    change (B (B.symm x)).val ∉ leftFourPunctureCircle
    rwa [B.apply_symm_apply]
  obtain ⟨f,hfSimple,hfTrace,hfW₀,hfW,hfWN,hF⟩ := four_puncture_right_loop_forces_seam_crossing
  let φ : C(Q,fourPuncturePlane) := ⟨B,B.continuous⟩
  let ψ : C(fourPuncturePlane,Q) := ⟨B.symm,B.symm.continuous⟩
  let f₀ := mapLoop ψ f
  have hSimple₀ : f₀.Simple := fun _ hs₀ _ hs₁ h => hfSimple hs₀ hs₁ (B.symm.injective h)
  have hToPlane (g : ClosedLoop Q) (hg : f₀.FreelyHomotopic g) :
      f.FreelyHomotopic (mapLoop φ g) := by
    have hHom := mapLoop_freelyHomotopic φ hg
    have he : mapLoop φ f₀ = f :=
      mapLoop_eq_of_pointwise f₀ φ f (fun t => B.apply_symm_apply (f.map t))
    rwa [he] at hHom
  have hMeet (g : ClosedLoop Q) (hg : f₀.FreelyHomotopic g) : (g.trace ∩ T).Nonempty := by
    have hHom := hToPlane g hg
    obtain ⟨x,hx,hxL⟩ := hF (mapLoop φ g) hHom
    obtain ⟨t,ht⟩ := hx
    refine ⟨g.map t,mem_range_self t,?_⟩
    change B (g.map t) = x at ht
    change x.val ∈ leftFourPunctureCircle at hxL
    change (B (g.map t)).val ∈ leftFourPunctureCircle
    exact ht.symm ▸ hxL
  obtain ⟨a,ha,g,hfg,hgSimple,hg⟩ :=
    convex_cut_loop_primitive_axis_inside_of_forced_compact_crossing Γ U
      (pieceComponent_invariant Δ K z) (cutComponent_geodesicallyConvex Δ K z)
      C rfl (pieceDomain_interior_eq_component Δ K z hz) (pieceDomain_invariant Δ K z)
      (pieceDomain_geodesicallyConvex Δ K z) f₀ hSimple₀ T hT hProper hMeet
  let a₀ := promoteInteriorCutAxis Δ K z a ha
  let ϕ : C(Q,OrbitSurface Δ) := ⟨Subtype.val ∘ J,continuous_subtype_val.comp J.continuous⟩
  have hAxis : mapLoop ϕ g = primitiveLoop Δ a₀ := by
    apply mapLoop_eq_of_pointwise
    intro t
    let y := a.axis ((t : ℝ) * a.period)
    have hy : y ∈ U := ha (mem_range_self _)
    have hgY : (g.map t).val = OrbitSurface.projection Γ y :=
      congrArg (fun p : ClosedLoop (OrbitSurface Γ) => p.map t) hg
    have hgExact : g.map t = ⟨OrbitSurface.projection Γ y,⟨y,hy,rfl⟩⟩ := Subtype.ext hgY
    change (J (g.map t)).val = OrbitSurface.projection Δ y
    rw [hgExact]
    exact componentOrbitHomeomorph_project Δ K z y hy
  have hMapTrace (g₀ : ClosedLoop Q) : (mapLoop ϕ g₀).trace ⊆ (W e) := by
    rintro p ⟨t,rfl⟩
    exact (J (g₀.map t)).property
  have hMapSimple (g₀ : ClosedLoop Q) (hg₀ : g₀.Simple) : (mapLoop ϕ g₀).Simple :=
    fun _ h₀ _ h₁ he => hg₀ h₀ h₁ (J.injective (Subtype.ext he))
  have hMap := mapLoop_freelyHomotopic ϕ hfg
  rw [hAxis] at hMap
  refine ⟨mapLoop ϕ f₀,a₀,hMapSimple f₀ hSimple₀,hMapTrace f₀,hMap,
    hAxis ▸ hMapSimple g hgSimple,hAxis ▸ hMapTrace g,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,hxK⟩ := hMeet g hfg
    obtain ⟨t,rfl⟩ := hx
    refine ⟨(J (g.map t)).val,?_,(hB (g.map t)).mpr hxK⟩
    rw [← hAxis]
    exact mem_range_self t
  · intro hSub
    apply four_puncture_one_winding_excludes_left_seam (hToPlane g hfg) hfW
    rintro x ⟨t,rfl⟩
    apply (hB (g.map t)).mp
    apply hSub
    rw [← hAxis]
    exact mem_range_self t
  · let H : fourPuncturePlane → OrbitSurface Δ := ϕ ∘ B.symm
    have hHO : Injective H := Subtype.val_injective.comp (J.injective.comp B.symm.injective)
    have hCuff : cuffLoop e ⊆ W e := by
      rw [native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
      exact subset_union_right
    have hNew : (mapLoop ϕ f₀).trace = H '' f.trace := by
      change range (H ∘ f.map) = H '' range f.map
      rw [range_comp]
    have hOld : H '' S = cuffLoop e := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change (J (B.symm y)).val ∈ cuffLoop e
        apply (hB (B.symm y)).mpr
        rwa [B.apply_symm_apply]
      · intro hx
        let x₀ : W e := ⟨x,hCuff hx⟩
        let y := B (J.symm x₀)
        refine ⟨y,?_,?_⟩
        · have he : (J (J.symm x₀)).val ∈ cuffLoop e := by
            rw [J.apply_symm_apply]
            exact hx
          exact (hB (J.symm x₀)).mp he
        · change (J (B.symm (B (J.symm x₀)))).val = _
          rw [B.symm_apply_apply,J.apply_symm_apply]
    obtain ⟨l,r,_,_,p,q,hNeP,hI,_,_,hL,hR⟩ := four_puncture_simple_loops_two_crossings
    have hR' : r.trace = f.trace := hR.trans hfTrace.symm
    have hL' : l.trace = S := hL
    refine ⟨H p,H q,hHO.ne hNeP,?_⟩
    rw [hNew,← hOld,← image_inter hHO,← hR',← hL',inter_comm,hI,image_pair]

  · have hPlaneSimple : (mapLoop φ g).Simple :=
      fun _ hs₀ _ hs₁ he => hgSimple hs₀ hs₁ (B.injective he)
    obtain ⟨E,hEg,hP₀,hP₁,hPN⟩ := four_puncture_replacement_jordan_marked_sides_of_winding
      f (mapLoop φ g) hPlaneSimple (hToPlane g hfg) hfW₀ hfW hfWN
    refine ⟨E,fun t => ?_,hP₀,hP₁,hPN⟩
    have he : (J (g.map t)).val = (primitiveLoop Δ a₀).map t :=
      congrArg (fun u : ClosedLoop (OrbitSurface Δ) => u.map t) hAxis
    refine ⟨he ▸ (J (g.map t)).property,?_⟩
    have hSubtype : J (g.map t) = ⟨(primitiveLoop Δ a₀).map t,he ▸ (J (g.map t)).property⟩ :=
      Subtype.ext he
    rw [←hSubtype]
    exact hEg t

/-- Opening one true cuff of two different pairs of pants yields a simple
primitive replacement in its actual open coarse component. Its actual
geodesic trace still crosses this specified original cuff. -/
theorem actual_ordered_cuff_primitive_replacement_with_marked_jordan_chart
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (a : PrimitiveAxis (DeckGroup Δ) univ),
      f.Simple ∧ f.trace ⊆ (W e) ∧
      f.FreelyHomotopic (primitiveLoop Δ a) ∧ (primitiveLoop Δ a).Simple ∧
      (primitiveLoop Δ a).trace ⊆ (W e) ∧
      ((primitiveLoop Δ a).trace ∩ cuffLoop e).Nonempty ∧
      (¬ (primitiveLoop Δ a).trace ⊆ cuffLoop e) ∧
      (∃ p q : OrbitSurface Δ, p ≠ q ∧ f.trace ∩ cuffLoop e = {p,q}) ∧
      ∃ (A : (W e) ≃ₜ fourEndedUnitPlane)
        (A₀ : (shore e 0) ≃ₜ TwicePuncturedDisk) (A₁ : (shore e 1) ≃ₜ TwicePuncturedDisk)
        (J₀ J₁ E : ℂ ≃ₜ ℂ),
        (∀ p : W e, p.val ∈ cuffLoop e ↔ ‖(A p).val‖ = 1) ∧
        orderedPantsShoreEndReadout Δ κ hi hs hd hf β ι e 0 A₀ ∧
        orderedPantsShoreEndReadout Δ κ hi hs hd hf β ι e 1 A₁ ∧
        J₀ (1/2) = 2/3 ∧ J₀ (-(1/2)) = -2/3 ∧ J₁ (1/2) = 0 ∧ J₁ (-(1/2)) = 1/2 ∧
        (∀ p : (shore e 0), (A p.val).val = J₀ (A₀ p).val) ∧
        (∀ p : (shore e 1), (A p.val).val = (‖J₁ (A₁ p).val‖⁻¹)^2 • J₁ (A₁ p).val) ∧
        (∀ t : unitInterval, ∃ ht : (primitiveLoop Δ a).map t ∈ W e,
          E (circleParam (t : ℝ)).val =
            (unitFourPuncturePlaneHomeomorph (A ⟨(primitiveLoop Δ a).map t,ht⟩)).val) ∧
        ‖E.symm 0‖ < 1 ∧ ‖E.symm 1‖ < 1 ∧ 1 < ‖E.symm (-1)‖ := by
  obtain ⟨A,A₀,A₁,J₀,J₁,hA,hA₀,hA₁,hI₀,hI₁,hO₀,hO₁,hRead₀,hRead₁⟩ :=
    actual_ordered_cuff_normalized_seam_chart_with_end_readout Δ κ hi hs hd hf β ι e hOmit hNe hPants
  obtain ⟨f,a,hf,hfW,hHom,ha,haW,hMeet,hExclude,hTwo,E,hParam,h₀,h₁,hN⟩ :=
    actual_ordered_cuff_replacement_from_seam_chart Δ κ hi hs hd hf β ι e hOmit A hA
  exact ⟨f,a,hf,hfW,hHom,ha,haW,hMeet,hExclude,hTwo,A,A₀,A₁,J₀,J₁,E,hA,
    hA₀,hA₁,hI₀,hI₁,hO₀,hO₁,hRead₀,hRead₁,hParam,h₀,h₁,hN⟩

theorem actual_ordered_cuff_simple_primitive_replacement_with_prototype
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (a : PrimitiveAxis (DeckGroup Δ) univ),
      f.Simple ∧ f.trace ⊆ (W e) ∧
      f.FreelyHomotopic (primitiveLoop Δ a) ∧ (primitiveLoop Δ a).Simple ∧
      (primitiveLoop Δ a).trace ⊆ (W e) ∧
      ((primitiveLoop Δ a).trace ∩ cuffLoop e).Nonempty ∧
      (¬ (primitiveLoop Δ a).trace ⊆ cuffLoop e) ∧
      ∃ p q : OrbitSurface Δ, p ≠ q ∧ f.trace ∩ cuffLoop e = {p,q} := by
  obtain ⟨f,a,hf,hfW,hHom,ha,haW,hMeet,hNC,hTwo,_⟩ :=
    actual_ordered_cuff_primitive_replacement_with_marked_jordan_chart Δ κ hi hs hd hf β ι
      e hOmit hNe hPants
  exact ⟨f,a,hf,hfW,hHom,ha,haW,hMeet,hNC,hTwo⟩

#print axioms actual_ordered_cuff_replacement_from_seam_chart
#print axioms actual_ordered_cuff_primitive_replacement_with_marked_jordan_chart
#print axioms actual_ordered_cuff_simple_primitive_replacement_with_prototype

/-- Opening one true cuff of two different pairs of pants yields a simple
primitive replacement in its actual open coarse component. Its actual
geodesic trace still crosses this specified original cuff. -/
theorem actual_ordered_cuff_simple_primitive_replacement
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (f : ClosedLoop (OrbitSurface Δ)) (a : PrimitiveAxis (DeckGroup Δ) univ),
      f.Simple ∧ f.trace ⊆ (W e) ∧
      f.FreelyHomotopic (primitiveLoop Δ a) ∧ (primitiveLoop Δ a).Simple ∧
      (primitiveLoop Δ a).trace ⊆ (W e) ∧
      ((primitiveLoop Δ a).trace ∩ cuffLoop e).Nonempty := by
  obtain ⟨f,a,hf,hfW,hHom,ha,haW,hMeet,_,_⟩ :=
    actual_ordered_cuff_simple_primitive_replacement_with_prototype Δ κ hi hs hd hf β ι e hOmit hNe hPants
  exact ⟨f,a,hf,hfW,hHom,ha,haW,hMeet⟩

#print axioms actual_ordered_cuff_simple_primitive_replacement

end WP.V5.BoundaryRelabelProposal

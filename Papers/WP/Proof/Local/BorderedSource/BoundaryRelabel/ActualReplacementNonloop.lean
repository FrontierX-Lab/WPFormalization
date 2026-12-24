import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffReplacementAxis
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedFourPunctureReplacement

/-! The actual marked Jordan partition forces distinct fine chambers
on the two signed sides of the replacement cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps WP.Topology.PlanarJordanBridge

/-- A Jordan parametrization of the actual replacement in the common
four-ended chart separates the actual open chamber when the new cuff is removed. -/
theorem actual_marked_replacement_complement_not_preconnected
    {X : Type*} [TopologicalSpace X] (W : Set X) (g : ClosedLoop X)
    (A : W ≃ₜ fourEndedUnitPlane) (E : ℂ ≃ₜ ℂ)
    (hParam : ∀ t : unitInterval, ∃ ht : g.map t ∈ W,
      E (circleParam (t : ℝ)).val = (unitFourPuncturePlaneHomeomorph (A ⟨g.map t,ht⟩)).val)
    (h₀ : ‖E.symm 0‖ < 1) (h₁ : ‖E.symm 1‖ < 1) (hN : 1 < ‖E.symm (-1)‖) :
    ¬ IsPreconnected (W \ g.trace) := by
  let T := A.trans unitFourPuncturePlaneHomeomorph
  let U : Set W := {p | p.val ∉ g.trace}
  let C : Set fourPuncturePlane := Subtype.val ⁻¹' (E '' sphere (0 : ℂ) 1)
  have hCurve (x : W) : (T x) ∈ C ↔ x.val ∈ g.trace := by
    constructor
    · rintro ⟨z,hz,hzT⟩
      obtain ⟨t,ht,hzE⟩ := circleParam_surjOn (mem_univ (⟨z,hz⟩ : sphere (0 : ℂ) 1))
      obtain ⟨htW,h⟩ := hParam ⟨t,ht⟩
      have h'x : T ⟨g.map ⟨t,ht⟩,htW⟩ = T x := by
        apply Subtype.ext
        have he : E (circleParam t).val = (T ⟨g.map ⟨t,ht⟩,htW⟩).val := h
        rw [hzE] at he
        exact he.symm.trans hzT
      exact ⟨⟨t,ht⟩,congrArg Subtype.val (T.injective h'x)⟩
    · rintro ⟨t,ht⟩
      obtain ⟨htW,h⟩ := hParam t
      have hx : (⟨g.map t,htW⟩ : W) = x := Subtype.ext ht
      refine ⟨(circleParam (t : ℝ)).val,(circleParam (t : ℝ)).property,?_⟩
      exact h.trans (congrArg (fun p : W => (T p).val) hx)
  have hImage : T '' U = Cᶜ := by
    ext p
    obtain ⟨x,rfl⟩ := T.surjective p
    rw [T.injective.mem_set_image]
    exact (not_congr (hCurve x)).symm
  have hSubtype : (Subtype.val : W → X) '' U = W \ g.trace := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.property,hp⟩
    · rintro ⟨hx,hg⟩
      exact ⟨⟨x,hx⟩,hg,rfl⟩
  intro h
  have hU := IsInducing.subtypeVal.isPreconnected_image.mp (hSubtype.symm ▸ h)
  apply four_puncture_replacement_complement_not_preconnected E h₀ h₁ hN
  exact hImage ▸ hU.image T T.continuous.continuousOn

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j

/-- The coarse component of the specified cuff is determined by any
actual coarse chamber containing its trace. -/
theorem ordered_cuff_coarse_chamber_eq_of_trace_sub
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (z : ℍ) (hz : z ∈ cutOpen Δ K)
    (hTrace : Classes.trace Δ (κ e) ⊆ ambientComponentImage Δ K z) :
    ambientComponentImage Δ K z = componentImage Δ K ((η).symm (parent (vAt (e,0)))) := by
  have hWhole := native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit
  let p := OrbitSurface.projection Δ ((Classes.representative Δ (κ e)).axis 0)
  have hp : p ∈ Classes.trace Δ (κ e) := ⟨_,mem_range_self _,rfl⟩
  have hx : p ∈ componentImage Δ K ((η).symm (parent (vAt (e,0)))) := hWhole.symm ▸ Or.inr hp
  exact ambient_images_eq_of_meet Δ K z _ hz ⟨p,hTrace hp,hx⟩

/-- If deleting the specified actual cuff while retaining all others gives
a chamber in which its trace separates, its two actual fine vertices differ. -/
theorem ordered_cuff_is_nonloop_of_disconnected_chamber
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (z : ℍ) (hz : z ∈ cutOpen Δ K)
    (hTrace : Classes.trace Δ (κ e) ⊆ ambientComponentImage Δ K z)
    (hSeparate : ¬ IsPreconnected (ambientComponentImage Δ K z \ Classes.trace Δ (κ e))) :
    (vAt (e,0)) ≠ (vAt (e,1)) := by
  let x := lift Δ K ((η).symm (parent (vAt (e,0))))
  have hWhole : ambientComponentImage Δ K x =
      componentImage Δ F ((α).symm (vAt (e,0))) ∪
        componentImage Δ F ((α).symm (vAt (e,1))) ∪ Classes.trace Δ (κ e) :=
    native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit
  have hEq : ambientComponentImage Δ K z = ambientComponentImage Δ K x :=
    ordered_cuff_coarse_chamber_eq_of_trace_sub Δ κ hi hs hd hf β ι e hOmit z hz hTrace
  intro hSame
  let y := lift Δ F ((α).symm (vAt (e,0)))
  have hSet : ambientComponentImage Δ K z =
      ambientComponentImage Δ F y ∪ Classes.trace Δ (κ e) := by
    rw [hEq,hWhole,← hSame,union_self]
    rfl
  have hFine : ambientComponentImage Δ F y ⊆ (Classes.trace Δ (κ e))ᶜ := by
    intro w hw hOn
    exact ambient_image_subset Δ F y hw
      ⟨κ e,(orderedCutEquiv Δ κ hi e).property,hOn⟩
  have hDiff : ambientComponentImage Δ K z \ Classes.trace Δ (κ e) =
      ambientComponentImage Δ F y := by
    rw [hSet]
    ext w
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,hFine h⟩⟩
  apply hSeparate
  rw [hDiff]
  exact (isPreconnected_connectedComponentIn : IsPreconnected (cutComponent Δ F y)).image
    _ (OrbitSurface.continuous_projection Δ).continuousOn

#print axioms actual_marked_replacement_complement_not_preconnected
#print axioms ordered_cuff_coarse_chamber_eq_of_trace_sub
#print axioms ordered_cuff_is_nonloop_of_disconnected_chamber

end WP.V5.BoundaryRelabelProposal

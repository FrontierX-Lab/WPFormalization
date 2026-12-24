import Papers.WP.Proof.Geometry.ActualCoarsePantsRank
import Papers.WP.Proof.Geometry.ActualOrderedLoopPantsShoreArea

/-! An additional compatible cuff in the old physical component belongs
on a signed side of the auxiliary cut that can support actual surgery. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge GlobalFactory RegionCompletion ConvexDomain
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (ι : Fin k ↪ Fin r)

local notation "C" => cutData Δ κ hi hs hd hf β
local notation "E" => orderedCut Δ (κ ∘ ι)
local notation "hiC" => hi.comp ι.injective
local notation "hsC" => fun i : Fin k => hs (ι i)
local notation "hdC" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "hS" => orderedCut_simple Δ (κ ∘ ι) hsC
local notation "hD" => orderedCut_disjoint Δ (κ ∘ ι) hdC
local notation "D" => cutData Δ (κ ∘ ι) hiC hsC hdC hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) hiC hsC hdC hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι

open _root_.Classical in
/-- If a through-cut cuff and an additional omitted cuff lie in the
same old component, some actual signed side after that cut has area
above one pant or is a one-holed torus. -/
theorem exists_actual_active_auxiliary_cuff_side
    (hPants : ∀ v : Fin (C).components, (C).genus v = 0 ∧ (C).boundaryCount v = 3)
    (j : Fin k) (i : Fin r) (hiOmit : i ∉ range ι)
    (v₀ : Components Δ ((E).erase (κ (ι j))))
    (p q : OrbitSurface Δ) (hp : p ∈ Classes.trace Δ (κ i))
    (hq : q ∈ Classes.trace Δ (κ (ι j)))
    (hp₀ : p ∈ componentImage Δ ((E).erase (κ (ι j))) v₀)
    (hq₀ : q ∈ componentImage Δ ((E).erase (κ (ι j))) v₀) :
    ∃ b : Bool,
      let v := ((globalSideEquiv Δ E hS hD).symm ((orderedCutEquiv Δ (κ ∘ ι) hiC) j,b)).1
      let z := lift Δ E v
      let hz := lift_mem Δ E v
      let G₀ := pieceGroup Δ E z
      let K := pieceDomain Δ E z
      let mass := (OrbitSurface.area G₀ (imageDomain G₀ K)).toReal
      2 * Real.pi < mass ∨ mass = 2 * Real.pi ∧
        (OriginalBD.borderedGeometry Δ E z hz hf hS hD).genus = 1 := by
  classical
  let c := κ (ι j)
  let F := (E).erase c
  let p₀ := nativeCoarsenVertex Δ E F (Finset.erase_subset _ _)
  let w := parent ((C).edgeVertex (i,0))
  let v := (η).symm w
  let u := sideVertex Δ (κ ∘ ι) hiC hsC hdC (j,0)
  have hpv : p ∈ componentImage Δ E v :=
    actual_removed_pants_cuff_in_coarse_chamber Δ κ hi hs hd hf β ι i hiOmit hp
  have hqU : q ∈ closure (componentImage Δ E u) := frontier_subset_closure
    (trace_subset_frontier_side_vertex Δ (κ ∘ ι) hiC hsC hdC (j,0) hq)
  have hqOpen : q ∈ complement Δ F := ambient_image_subset Δ F (lift Δ F v₀) hq₀
  have hpV : p ∈ componentImage Δ F (p₀ v) :=
    native_coarse_chamber_contains_fine Δ E F (Finset.erase_subset _ _) v hpv
  have hqV : q ∈ componentImage Δ F (p₀ u) :=
    mem_coarse_chamber_of_closure Δ E F (Finset.erase_subset _ _) u hqU hqOpen
  have hpEq : p₀ v = v₀ := by
    by_contra h
    exact Set.disjoint_left.mp (componentImages_disjoint Δ F h) hpV hp₀
  have hqEq : p₀ u = v₀ := by
    by_contra h
    exact Set.disjoint_left.mp (componentImages_disjoint Δ F h) hqV hq₀
  have hCase := (native_coarsen_erase_eq_iff Δ (κ ∘ ι) hiC hsC hdC j v u).mp
    (hpEq.trans hqEq.symm)
  obtain ⟨j',hj'⟩ : ∃ j' : Fin 2, sideVertex Δ (κ ∘ ι) hiC hsC hdC (j,j') = v := by
    rcases hCase with he | he
    · exact ⟨0,he.symm⟩
    · exact he.1
  let b : Bool := finTwoEquiv j'
  have hSide := actual_ordered_edge_signed_factory_vertex Δ (κ ∘ ι) hiC hsC hdC hf β j b
  have hSideEq :
      ((globalSideEquiv Δ E hS hD).symm ((orderedCutEquiv Δ (κ ∘ ι) hiC) j,b)).1 = v := by
    rw [hSide,show finTwoEquiv.symm b = j' from finTwoEquiv.symm_apply_apply _]
    change (η).symm ((η) (sideVertex Δ (κ ∘ ι) hiC hsC hdC (j,j'))) = v
    rwa [Equiv.symm_apply_apply]
  have hOne : 0 < (Finset.univ.filter (fun i' : Fin r =>
      i' ∉ range ι ∧ parent ((C).edgeVertex (i',0)) = w)).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiOmit,rfl⟩⟩
  have hClass := actual_coarse_chamber_large_or_torus_of_removed_pants_cuff Δ κ hi hs hd hf β
    ι w hPants hOne
  let z := lift Δ E v
  let hz := lift_mem Δ E v
  let G₀ := pieceGroup Δ E z
  let K := pieceDomain Δ E z
  have hMass : (OrbitSurface.area Δ).real (componentImage Δ E v) =
      (OrbitSurface.area G₀ (imageDomain G₀ K)).toReal := by
    change (OrbitSurface.area Δ (ambientComponentImage Δ E z)).toReal = _
    rw [canonical_area_interior Δ E z hz,canonicalArea_univ G₀ K
      (pieceDomain_invariant Δ E z) (pieceDomain_closed Δ E z)]
  have hGenus : (OriginalBD.borderedGeometry Δ E z hz hf hS hD).genus = (D).genus w :=
    pieceAt_genus Δ (κ ∘ ι) hiC hsC hdC hf β w
  refine ⟨b,?_⟩
  dsimp only
  rw [hSideEq,hGenus,← hMass]
  exact hClass

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

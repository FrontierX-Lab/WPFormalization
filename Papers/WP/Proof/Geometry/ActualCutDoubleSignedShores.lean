import Papers.WP.Proof.Geometry.ActualSelectedPieceFermiSeamReadout
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! The same signed frontier in the original surface is precisely the
same physical seam of its actual doubled cut piece. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.V5.Stage1.CoreDoubleSeam MarkedCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hK" => pieceDomain_geodesicallyConvex Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "E" => wallEvenSL Γ C z hZ
local notation "πD" => OrbitSurface.projection E

private theorem frontier_lift_projection_eq_boundaryLineTrace_image
    (c : Classes.Primitive Δ) (g : Δ) (hg : axisLift Δ c g ⊆ frontier C) :
    πD '' axisLift Δ c g = (wallLeftMap Γ C z hZ ∘ Subtype.val) ''
      boundaryLineTrace Γ C hI hC (liftFrame Δ c g) := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨boundaryProjection Γ C hI hC ⟨x,hg hx⟩,?_,?_⟩
    · refine ⟨⟨x,hg hx⟩,?_,rfl⟩
      change x ∈ range (conjugateAxis (liftFrame Δ c g))
      exact (axisLift_eq_normalized Δ c g) ▸ hx
    · exact wallLeftMap_restricted Γ C z hZ ⟨x,(pieceDomain_closed Δ F z).frontier_subset (hg hx)⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change x.val ∈ range (conjugateAxis (liftFrame Δ c g)) at hx
    refine ⟨x.val,(axisLift_eq_normalized Δ c g).symm ▸ hx,?_⟩
    exact (wallLeftMap_restricted Γ C z hZ
      ⟨x.val,(pieceDomain_closed Δ F z).frontier_subset x.property⟩).symm

include hs hd

/-- An original boundary-line catalogue component embeds into the
actual double exactly as its whole original lifted shoreline. -/
theorem actual_cut_boundary_component_image_in_double (i : BoundaryCutLift Δ F z) :
    πD '' axisLift Δ i.val.1.val i.val.2 =
      (wallLeftMap Γ C z hZ ∘ Subtype.val) '' connectedComponent
        (boundaryCutLiftPoint Δ F z i) := by
  have hi : range (conjugateAxis (liftFrame Δ i.val.1.val i.val.2)) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact i.property
  rw [frontier_lift_projection_eq_boundaryLineTrace_image Δ F z hz _ _ i.property,
    boundaryLineTrace_eq_component Γ C hI hC hG _ hi _ (boundaryCutLiftPoint_mem_trace Δ F z i)]

/-- Different signed sides of the same original cuff have disjoint
projected frontiers in the actual double, and equal signed sides have
the same whole projected frontier. -/
theorem actual_cutShore_same_doubleTrace_iff (c : Classes.Primitive Δ) (hc : c ∈ F) (g d : Δ)
    (hg : axisLift Δ c g ⊆ frontier C) (hd' : axisLift Δ c d ⊆ frontier C) :
    (πD '' axisLift Δ c g = πD '' axisLift Δ c d ↔
      cutLiftSide Δ z c g = cutLiftSide Δ z c d) ∧
    (cutLiftSide Δ z c g ≠ cutLiftSide Δ z c d →
      Disjoint (πD '' axisLift Δ c g) (πD '' axisLift Δ c d)) := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  let i : BoundaryCutLift Δ F z := ⟨(⟨c,hc⟩,g),hg⟩
  let j : BoundaryCutLift Δ F z := ⟨(⟨c,hc⟩,d),hd'⟩
  let f : boundary Γ C → OrbitSurface E := wallLeftMap Γ C z hZ ∘ Subtype.val
  have hInj : Function.Injective f :=
    (wallOrbitMap_isometry Γ C z hZ hI hC hK hG 1
      (wallGeneratedGroup Γ C z hZ).one_mem).injective.comp Subtype.val_injective
  have hG' := actual_cut_boundary_component_image_in_double Δ F hs hd z hz i
  have hD' := actual_cut_boundary_component_image_in_double Δ F hs hd z hz j
  change πD '' axisLift Δ c g = f '' connectedComponent (boundaryCutLiftPoint Δ F z i) at hG'
  change πD '' axisLift Δ c d = f '' connectedComponent (boundaryCutLiftPoint Δ F z j) at hD'
  rw [hG',hD']
  have hOfMeet (q : OrbitSurface E)
      (hi : q ∈ f '' connectedComponent (boundaryCutLiftPoint Δ F z i))
      (hj : q ∈ f '' connectedComponent (boundaryCutLiftPoint Δ F z j)) :
      cutLiftSide Δ z c g = cutLiftSide Δ z c d := by
    obtain ⟨p,hp,rfl⟩ := hi
    obtain ⟨w,hw,he⟩ := hj
    have hp' : p ∈ connectedComponent (boundaryCutLiftPoint Δ F z j) := hInj he ▸ hw
    have he' : boundaryCutLiftComponent Δ F z i = boundaryCutLiftComponent Δ F z j :=
      ConnectedComponents.coe_eq_coe.mpr
        ((connectedComponent_eq hp).trans (connectedComponent_eq hp').symm)
    exact congrArg Prod.snd (signature_eq_of_component Δ F hs hd z hz i j he')
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro he
    let q := f (boundaryCutLiftPoint Δ F z i)
    have hq : q ∈ f '' connectedComponent (boundaryCutLiftPoint Δ F z i) :=
      mem_image_of_mem _ mem_connectedComponent
    exact hOfMeet q hq (he ▸ hq)
  · intro he
    have hEq := boundaryCutLiftComponent_eq_of_signature Δ F hs hd z hz i j (Prod.ext rfl he)
    exact congrArg (fun K => f '' K) (ConnectedComponents.coe_eq_coe.mp hEq)
  · intro hne
    refine Set.disjoint_left.mpr ?_
    intro x h₀ h₁
    exact hne (hOfMeet x h₀ h₁)

/-- The same signed actual frontier has a shared primitive seam with
both original lines occurring among that seam's original double lifts. -/
theorem actual_common_doubled_seam_of_same_shore (c : Classes.Primitive Δ) (hc : c ∈ F)
    (g d : Δ) (hg : axisLift Δ c g ⊆ frontier C) (hd' : axisLift Δ c d ⊆ frontier C)
    (hSide : cutLiftSide Δ z c g = cutLiftSide Δ z c d) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    ∃ k ∈ seamClasses Γ C hI hC hK hG z hZ (selected_piece_boundary_isCompact Δ F hs hd z hz),
      ∃ p q : E, axisLift Δ c g = axisLift E k p ∧ axisLift Δ c d = axisLift E k q := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  obtain ⟨hA,k,hk,_,hAxis,_,_,hTrace,_⟩ :=
    selected_piece_fermi_seam_readout Δ F hs hd z hz c hc g hg
  have hG' : Classes.trace E k = πD '' axisLift Δ c g := hTrace.trans (congrArg _ hAxis)
  have hD' : Classes.trace E k = πD '' axisLift Δ c d :=
    hG'.trans ((actual_cutShore_same_doubleTrace_iff Δ F hs hd z hz c hc g d hg hd').1.mpr hSide)
  have hLift (w : Δ) (he : Classes.trace E k = πD '' axisLift Δ c w) :
      ∃ p : E, axisLift Δ c w = axisLift E k p := by
    have hNon : (axisLift Δ c w).Nonempty := by
      rw [axisLift_eq_normalized]
      exact range_nonempty _
    obtain ⟨x,hx⟩ := hNon
    have hx' : πD x ∈ Classes.trace E k := he.symm ▸ mem_image_of_mem _ hx
    obtain ⟨y,hy,hxy⟩ := hx'
    obtain ⟨p,hp⟩ := (OrbitSurface.projection_eq_iff E y x).mp hxy
    have hy' : x ∈ axisLift E k p := ⟨y,hy,hp⟩
    have hLine₀ : range (conjugateAxis (liftFrame Δ c w)) = axisLift Δ c w :=
      (axisLift_eq_normalized Δ c w).symm
    have hLine₁ : range (conjugateAxis (liftFrame E k p)) = axisLift E k p :=
      (axisLift_eq_normalized E k p).symm
    let T := seamClasses Γ C hI hC hK hG z hZ (selected_piece_boundary_isCompact Δ F hs hd z hz)
    have hS := seamClasses_simple Γ C hI hC hK hG z hZ
      (selected_piece_boundary_isCompact Δ F hs hd z hz)
    have hDisj := seamClasses_disjoint Γ C hI hC hK hG z hZ
      (selected_piece_boundary_isCompact Δ F hs hd z hz)
    obtain ⟨r,hr,hBox⟩ := cut_line_neighborhood E T hS hDisj (axisLift E k p)
      ⟨k,hk,p,rfl⟩ x hy'
    let a := conjugateAxis (liftFrame Δ c w)
    let b := conjugateAxis (liftFrame E k p)
    have ha := isometry_conjugateAxis (liftFrame Δ c w)
    have hb := isometry_conjugateAxis (liftFrame E k p)
    obtain ⟨t,ht⟩ := hLine₀.symm ▸ hx
    let v := a (t+r/2)
    have hv : v ∈ axisLift Δ c w := hLine₀ ▸ mem_range_self (t+r/2)
    have hvB : v ∈ ball x r := by
      rw [mem_ball,← ht]
      change dist (a (t+r/2)) (a t) < r
      rw [ha.dist_eq, Real.dist_eq]
      rw [show t+r/2-t = r/2 by ring, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hvNot : x ≠ v := by
      rw [← ht]
      exact fun eq => (ne_of_lt (lt_add_of_pos_right t (half_pos hr))) (ha.injective eq)
    have hvCut : v ∈ upstairsCut E T := ⟨k,hk,he.symm ▸ mem_image_of_mem _ hv⟩
    have hv' := (hBox.subset ⟨hvB,hvCut⟩).2
    exact ⟨p,hLine₀.symm.trans ((line_range_eq_of_two_points a b ha hb hvNot
      (hLine₀.symm ▸ hx) (hLine₀.symm ▸ hv) (hLine₁.symm ▸ hy') (hLine₁.symm ▸ hv')).trans hLine₁)⟩
  obtain ⟨p,hp⟩ := hLift g hG'
  obtain ⟨q,hq⟩ := hLift d hD'
  exact ⟨k,hk,p,q,hp,hq⟩

end WP.Geometry.HyperbolicModel.FiniteCut

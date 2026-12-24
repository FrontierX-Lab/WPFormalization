import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open PrimitiveAxisBridge ConvexDomain Axial GlobalFactory IntrinsicBoundary RegionCompletion
open MarkedCut
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- An ambient fiber on one actual boundary line is already an intrinsic orbit fiber. -/
theorem line_ambient_fiber (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hc : c ∈ F) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) (x y : ℍ)
    (hx : x ∈ axisLift Δ c γ) (hy : y ∈ axisLift Δ c γ)
    (he : OrbitSurface.projection Δ x = OrbitSurface.projection Δ y) :
    OrbitSurface.projection (pieceGroup Δ F z) x =
      OrbitSurface.projection (pieceGroup Δ F z) y := by
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp he
  have hy' : y ∈ axisLift Δ c (δ * γ) := by
    obtain ⟨t, ht⟩ := (mem_axisLift Δ c γ x).mp hx
    exact (mem_axisLift Δ c (δ * γ) y).mpr ⟨t, by rw [mul_smul, ht, hδ]⟩
  have hline := axisLift_eq_of_meet Δ c (hs c hc) (δ * γ) γ ⟨y, hy', hy⟩
  have hpres (t : ℝ) : (δ : SL(2, ℝ)) • conjugateAxis (liftFrame Δ c γ) t ∈
      range (conjugateAxis (liftFrame Δ c γ)) := by
    rw [← axisLift_eq_normalized, ← hline, axisLift_eq_normalized]
    exact ⟨t, by simp only [conjugateAxis, liftFrame, Subgroup.coe_mul, mul_smul]⟩
  have hδU := boundary_line_stabilizer_mem_pieceStabilizer Δ F hs hd z hz c hc γ δ hL hpres
  let η : pieceGroup Δ F z := ⟨δ, Subgroup.mem_map.mpr ⟨δ, hδU, rfl⟩⟩
  exact (OrbitSurface.projection_eq_iff (pieceGroup Δ F z) x y).mpr ⟨η, hδ⟩

theorem rawTrace_component (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (i : BoundaryCutLift Δ F z)
    (q : boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    q ∈ boundaryLineTrace (pieceGroup Δ F z) (pieceDomain Δ F z)
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
        (liftFrame Δ i.val.1.val i.val.2) ↔
      ConnectedComponents.mk q = boundaryCutLiftComponent Δ F z i := by
  have hP : range (conjugateAxis (liftFrame Δ i.val.1.val i.val.2)) ⊆
      frontier (pieceDomain Δ F z) := by
    rw [← axisLift_eq_normalized]
    exact i.property
  rw [boundaryLineTrace_eq_component _ _ _ _
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) _ hP
    (boundaryCutLiftPoint Δ F z i) (boundaryCutLiftPoint_mem_trace Δ F z i)]
  exact ConnectedComponents.coe_eq_coe'.symm

variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "v" a:max => Equiv.symm α a
local notation "z" a:max => GlobalFactory.lift Δ F (Equiv.symm α a)
local notation "Γ" a:max => groupAt Δ F (Equiv.symm α a)
local notation "C" a:max => pieceDomain Δ F (GlobalFactory.lift Δ F (Equiv.symm α a))
local notation "B" a:max => bordered Δ F hf hS hD (Equiv.symm α a)
local notation "P" a:max => pieceAt Δ κ hi hs hd hf β a

/-- Exactly the original completed pieces, with their original dependent point types. -/
abbrev Pieces : Type := Σ a : Fin (D).components, (P a).model.surface.Point

def ambientPoint (q : Pieces Δ κ hi hs hd hf β) : OrbitSurface Δ := (P q.1).point q.2

def sideIndex (e : Fin k) (j : Fin 2) : Fin (D).components := (D).edgeVertex (e, j)
local notation "a" e:max j:max => sideIndex Δ κ hi hs hd hf β e j

def sideBoundaryIndex (e : Fin k) (j : Fin 2) : Fin (B (a e j)).boundaries :=
  (halfSideEquiv Δ κ hi hs hd hf β (a e j)).symm ⟨(e, j), rfl⟩

def sideRawLift (e : Fin k) (j : Fin 2) : BoundaryCutLift Δ F (z(a e j)) :=
  boundaryComponentLift Δ F hS hD (z(a e j)) (lift_mem Δ F _)
    (physicalIndex Δ F (z(a e j)) (lift_mem Δ F _) hf hS hD
      (sideBoundaryIndex Δ κ hi hs hd hf β e j))

theorem sideRawLift_class (e : Fin k) (j : Fin 2) :
    (sideRawLift Δ κ hi hs hd hf β e j).val.1.val = κ e := by
  have h₁ := boundary_projection_original Δ F (z(a e j)) (lift_mem Δ F _) hf hS hD
    (sideBoundaryIndex Δ κ hi hs hd hf β e j)
  have h₂ := MarkedCut.boundary_eq Δ κ hi hs hd hf β (a e j)
    (sideBoundaryIndex Δ κ hi hs hd hf β e j)
  have h := h₁.symm.trans h₂
  simpa only [sideRawLift, sideBoundaryIndex, Equiv.apply_symm_apply] using h

def sideDeck (e : Fin k) (j : Fin 2) : Δ := (sideRawLift Δ κ hi hs hd hf β e j).val.2

theorem sideLine_frontier (e : Fin k) (j : Fin 2) :
    axisLift Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j) ⊆ frontier (C (a e j)) := by
  have h := (sideRawLift Δ κ hi hs hd hf β e j).property
  rw [sideRawLift_class] at h
  exact h

def sideTrace (e : Fin k) (j : Fin 2) : Set (boundary (Γ(a e j)) (C (a e j))) :=
  boundaryLineTrace (Γ(a e j)) (C (a e j)) (pieceDomain_invariant Δ F _)
    (pieceDomain_closed Δ F _) (liftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j))

def sideCircle (e : Fin k) (j : Fin 2) :
    AddCircle (Classes.length Δ (κ e)) ≃ₜ sideTrace Δ κ hi hs hd hf β e j :=
  Classical.choose (cutLift_boundary_circle_homeomorph Δ F hS hD (z(a e j))
    (lift_mem Δ F _) (κ e) (orderedCutEquiv Δ κ hi e).property
    (sideDeck Δ κ hi hs hd hf β e j) (sideLine_frontier Δ κ hi hs hd hf β e j))

theorem sideCircle_value (e : Fin k) (j : Fin 2) (t : ℝ) :
    (sideCircle Δ κ hi hs hd hf β e j (t : AddCircle (Classes.length Δ (κ e)))).val.val.val =
      OrbitSurface.projection (Γ(a e j)) (cutLiftAxis Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j) t) :=
  Classical.choose_spec (cutLift_boundary_circle_homeomorph Δ F hS hD (z(a e j))
    (lift_mem Δ F _) (κ e) (orderedCutEquiv Δ κ hi e).property
    (sideDeck Δ κ hi hs hd hf β e j) (sideLine_frontier Δ κ hi hs hd hf β e j)) t

def sidePoint (e : Fin k) (j : Fin 2) (t : AddCircle (Classes.length Δ (κ e))) :
    (B (a e j)).surface.Point := (sideCircle Δ κ hi hs hd hf β e j t).val.val

def side (e : Fin k) (j : Fin 2) (t : AddCircle (Classes.length Δ (κ e))) :
    Pieces Δ κ hi hs hd hf β := ⟨a e j, sidePoint Δ κ hi hs hd hf β e j t⟩

theorem side_ambient_real (e : Fin k) (j : Fin 2) (t : ℝ) :
    ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e j t) =
      OrbitSurface.projection Δ ((Classes.representative Δ (κ e)).axis t) := by
  change ambientMap Δ F (z(a e j))
    (sideCircle Δ κ hi hs hd hf β e j (t : AddCircle (Classes.length Δ (κ e)))).val.val.val = _
  rw [sideCircle_value, ambientMap_project]
  exact OrbitSurface.projection_smul Δ (sideDeck Δ κ hi hs hd hf β e j) _

theorem side_continuous (e : Fin k) (j : Fin 2) :
    Continuous (side Δ κ hi hs hd hf β e j) :=
  continuous_sigmaMk.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp (sideCircle Δ κ hi hs hd hf β e j).continuous))

theorem sidePoint_boundary (e : Fin k) (j : Fin 2)
    (t : AddCircle (Classes.length Δ (κ e))) :
    sidePoint Δ κ hi hs hd hf β e j t ∈ boundary (Γ(a e j)) (C (a e j)) :=
  (sideCircle Δ κ hi hs hd hf β e j t).val.property

theorem side_ambient_equal (e : Fin k) (t : AddCircle (Classes.length Δ (κ e))) :
    ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e 0 t) =
      ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e 1 t) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [side_ambient_real, side_ambient_real]

theorem sideTrace_component (e : Fin k) (j : Fin 2) (q : boundary (Γ(a e j)) (C (a e j))) :
    q ∈ sideTrace Δ κ hi hs hd hf β e j ↔ ConnectedComponents.mk q =
      physicalIndex Δ F (z(a e j)) (lift_mem Δ F _) hf hS hD
        (sideBoundaryIndex Δ κ hi hs hd hf β e j) := by
  have h := rawTrace_component Δ F hS hD (z(a e j)) (lift_mem Δ F _)
    (sideRawLift Δ κ hi hs hd hf β e j) q
  rw [sideRawLift_class] at h
  have hcomp := boundaryComponentLift_spec Δ F hS hD (z(a e j)) (lift_mem Δ F _)
    (physicalIndex Δ F (z(a e j)) (lift_mem Δ F _) hf hS hD
      (sideBoundaryIndex Δ κ hi hs hd hf β e j))
  change boundaryCutLiftComponent Δ F (z(a e j)) (sideRawLift Δ κ hi hs hd hf β e j) = _ at hcomp
  rwa [hcomp] at h

theorem sidePoint_component (e : Fin k) (j : Fin 2)
    (t : AddCircle (Classes.length Δ (κ e))) :
    ConnectedComponents.mk (⟨sidePoint Δ κ hi hs hd hf β e j t,
      sidePoint_boundary Δ κ hi hs hd hf β e j t⟩ : boundary (Γ(a e j)) (C (a e j))) =
        physicalIndex Δ F (z(a e j)) (lift_mem Δ F _) hf hS hD
          (sideBoundaryIndex Δ κ hi hs hd hf β e j) :=
  (sideTrace_component Δ κ hi hs hd hf β e j
    (sideCircle Δ κ hi hs hd hf β e j t).val).mp
      (sideCircle Δ κ hi hs hd hf β e j t).property

theorem sidePoint_surjective_component (e : Fin k) (j : Fin 2)
    (q : boundary (Γ(a e j)) (C (a e j)))
    (hq : ConnectedComponents.mk q = physicalIndex Δ F (z(a e j)) (lift_mem Δ F _) hf hS hD
      (sideBoundaryIndex Δ κ hi hs hd hf β e j)) :
    ∃ t : AddCircle (Classes.length Δ (κ e)), sidePoint Δ κ hi hs hd hf β e j t = q.val := by
  let u : sideTrace Δ κ hi hs hd hf β e j := ⟨q, (sideTrace_component Δ κ hi hs hd hf β e j
    q).mpr hq⟩
  exact ⟨(sideCircle Δ κ hi hs hd hf β e j).symm u,
    congrArg (fun w : sideTrace Δ κ hi hs hd hf β e j => w.val.val)
      ((sideCircle Δ κ hi hs hd hf β e j).apply_symm_apply u)⟩

theorem side_ambient_injective (e : Fin k) (j : Fin 2) :
    Function.Injective (fun t => ambientPoint Δ κ hi hs hd hf β (side Δ κ hi hs hd hf β e j t))
      := by
  intro s t he
  apply (sideCircle Δ κ hi hs hd hf β e j).injective
  let u := sideCircle Δ κ hi hs hd hf β e j s
  let w := sideCircle Δ κ hi hs hd hf β e j t
  have hP : range (conjugateAxis (liftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j))) ⊆
      frontier (C (a e j)) := by
    rw [← axisLift_eq_normalized]
    exact sideLine_frontier Δ κ hi hs hd hf β e j
  obtain ⟨r, hr⟩ := (boundaryLineTrace_mem_iff _ _ _ _ _ hP u.val).mp u.property
  obtain ⟨q, hq⟩ := (boundaryLineTrace_mem_iff _ _ _ _ _ hP w.val).mp w.property
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change ambientMap Δ F (z(a e j)) u.val.val.val =
    ambientMap Δ F (z(a e j)) w.val.val.val at he
  rw [← hr, ← hq, ambientMap_project, ambientMap_project] at he
  rw [← hr, ← hq]
  apply line_ambient_fiber Δ F hS hD (z(a e j)) (lift_mem Δ F _) (κ e)
    (orderedCutEquiv Δ κ hi e).property (sideDeck Δ κ hi hs hd hf β e j)
    (sideLine_frontier Δ κ hi hs hd hf β e j) _ _ ?_ ?_ he
  · exact (axisLift_eq_normalized Δ _ _).symm ▸ mem_range_self r
  · exact (axisLift_eq_normalized Δ _ _).symm ▸ mem_range_self q

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

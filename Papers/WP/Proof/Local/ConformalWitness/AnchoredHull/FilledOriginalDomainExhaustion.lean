import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledOriginalDomainLoops
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalNonElementaryAnchor

/-! Capturing arbitrary old loops by compact smooth domains eliminates
the separate simple-loop generation step in the original cusp filling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FiniteCuspCap

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)

local instance exhaustionLiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance exhaustionLiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "S" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group
local notation "A" => OrbitSurface.area l.group
local notation "T" => FilledPoint l.group

/-- A usual smooth exhaustion and the actual cap topology suffice for the
original simply connected cusp filling. The whole based loop first lifts
with its precompact domain and then moves into the native cap. -/
theorem actual_filled_simplyConnected_of_finite_cap_topology
    (x : ℍ) (hNonElem : ¬ IsCyclic Γ) (hInfinite : A univ = ⊤)
    (hFiniteSide : ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c, A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤)
    (hCap : ∀ (c : Classes.Primitive l.group) (z : ℍ), π z ∉ Classes.trace l.group c →
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      A (connectedComponentIn (Classes.trace l.group c)ᶜ (π z)) ≠ ⊤ →
      let J := pieceGroup l.group {c} z
      let C := pieceDomain l.group {c} z
      SimplyConnectedSpace (oldPoint J '' imageDomain J C ∪ AddedCenters J : Set (FilledPoint J)))
    (D : ℕ → Set S)
    (hD : ∀ n, IsOpen (D n) ∧ IsConnected (D n) ∧ IsCompact (closure (D n)) ∧
      HasNativeSmoothBoundary l.group (D n))
    (hNest : ∀ n, closure (D n) ⊆ D (n+1)) (hCover : ⋃ n, D n = univ) :
    SimplyConnectedSpace T := by
  let o := π x
  let y := oldPoint l.group o
  obtain ⟨Λ,K,_,_,_,hK,hoK,_,_,hKsub⟩ :=
    exists_original_nonnelementary_hull_anchor Γ l x hNonElem
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace S :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace T := filled_pathConnectedSpace l.group
  have hZero (q : FundamentalGroup T y) : q = 1 := by
    obtain ⟨v,rfl⟩ := oldPoint_fundamentalGroup_surjective l.group o q
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
    let L := K ∪ range p
    have hL : IsCompact L := hK.union (isCompact_range p.continuous)
    have hMono : Monotone D := monotone_nat_of_le_succ fun n => subset_closure.trans (hNest n)
    obtain ⟨n,hn⟩ := hL.elim_directed_cover D (fun n => (hD n).1)
      (by rw [hCover]; exact subset_univ _) hMono.directed_le
    let Ω := D n
    have hΩ : IsOpen Ω := (hD n).1
    have ho : o ∈ Ω := hn (Or.inl hoK)
    have hNon := (hKsub Ω (subset_union_left.trans hn)).1
    let : PathConnectedSpace Ω := isPathConnected_iff_pathConnectedSpace.mp
      (hΩ.isConnected_iff_isPathConnected.mp (hD n).2.1)
    let p₀ : closure Ω := ⟨o,subset_closure ho⟩
    have hIn (t : unitInterval) : p t ∈ closure Ω :=
      subset_closure (hn (Or.inr (mem_range_self t)))
    let P : Path p₀ p₀ :=
      { toFun := fun t => ⟨p t,hIn t⟩
        continuous_toFun := p.continuous.subtype_mk hIn
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    have hLocal :=
      actual_filled_domain_map_eq_one_of_finite_cap_topology Γ l Ω x hΩ ho
        (hD n).2.2.1 (hD n).2.2.2 hNon hInfinite hFiniteSide hCap
        p₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk P))
    exact hLocal
  let : Subsingleton (FundamentalGroup T y) := ⟨fun a b => (hZero a).trans (hZero b).symm⟩
  apply (simply_connected_iff_unique_homotopic T).mpr
  refine ⟨⟨y⟩,fun a b => ?_⟩
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)
  let : Subsingleton (FundamentalGroup T a) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath a y)).toEquiv.subsingleton
  refine ⟨⟨⟨p⟩,fun q => ?_⟩⟩
  have hq : q.trans p.symm = (1 : FundamentalGroup T a)  := @Subsingleton.elim (FundamentalGroup T a) inferInstance _ _
  calc
    q = (q.trans p.symm).trans p := by
      simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    _ = p := by
      rw [hq]
      exact Path.Homotopic.Quotient.refl_trans _

end WP.V5.Local.ConformalWitness.AnchoredHull

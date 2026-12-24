import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalHullBasepoint
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalProjectedHullSeparation
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeSmoothExhaustion
import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard

/-! Compact original sign domains provide exactly the directed geometric
input used by the finite signed-core union argument. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Stage1 WP.V5.Stage1.CyclicMetric WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "π" => OrbitSurface.projection l.group

/-- An original domain with its smooth frontier, selected lift and genuinely
noncyclic monodromy. Its hull is determined by its inclusion in the surface. -/
structure ActualSignCoreDomain where
  region : Set (OrbitSurface l.group)
  base : ℍ
  base_mem : π base ∈ region
  region_open : IsOpen region
  region_connected : IsConnected region
  closure_compact : IsCompact (closure region)
  frontier_smooth : HasNativeSmoothBoundary l.group region
  monodromy_noncyclic : ¬ IsCyclic (componentGroup l.group region base)

/-- The same original projected core of the indexed smooth domain. -/
def ActualSignCoreDomain.hull (i : ActualSignCoreDomain Γ l) : Set (OrbitSurface l.group) :=
  π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l i.region i.base)

abbrev PositiveCoreDomain (f : OrbitSurface l.group → ℝ) :=
  {i : ActualSignCoreDomain Γ l // ∀ z ∈ closure i.region, 0 < f z}

private theorem PositiveCoreDomain.closure_subset_component
    {f : OrbitSurface l.group → ℝ} (i : PositiveCoreDomain Γ l f) :
    closure i.val.region ⊆ connectedComponentIn {z | 0 < f z} (π i.val.base) :=
  i.val.region_connected.closure.isPreconnected.subset_connectedComponentIn
    (subset_closure i.val.base_mem) i.property

/-- Two witnesses in one actual sign component lie in a third smooth domain
in the same component. The construction joins their compact closures by an
actual path in the sign component before smoothing. -/
theorem actual_sign_core_domains_directed
    {f : OrbitSurface l.group → ℝ} (hfCont : Continuous f)
    (hf : ∀ z : ℍ, ContDiffAt ℝ (⊤ : ENat) (realComplexLift l.group f) (z : ℂ))
    (i j : PositiveCoreDomain Γ l f)
    (hSame : connectedComponentIn {z | 0 < f z} (π i.val.base) =
      connectedComponentIn {z | 0 < f z} (π j.val.base)) :
    ∃ k : PositiveCoreDomain Γ l f,
      connectedComponentIn {z | 0 < f z} (π k.val.base) =
        connectedComponentIn {z | 0 < f z} (π i.val.base) ∧
      i.val.hull Γ l ⊆ k.val.hull Γ l ∧ j.val.hull Γ l ⊆ k.val.hull Γ l := by
  let S : Set (OrbitSurface l.group) := {z | 0 < f z}
  let D := connectedComponentIn S (π i.val.base)
  have hDi : closure i.val.region ⊆ D := i.closure_subset_component Γ l
  have hDj : closure j.val.region ⊆ D := by
    rw [show D = connectedComponentIn S (π j.val.base) from hSame]
    exact j.closure_subset_component Γ l
  have hdI := hDi (subset_closure i.val.base_mem)
  have hdJ := hDj (subset_closure j.val.base_mem)
  let : LocallyPathConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  have hOpen : IsOpen S := isOpen_lt continuous_const hfCont
  have hConn : IsConnected D := isConnected_connectedComponentIn_iff.mpr
    (connectedComponentIn_subset S (π i.val.base) hdI)
  have hPath := (hOpen.connectedComponentIn.isConnected_iff_isPathConnected.mp hConn)
  obtain ⟨p, hp⟩ := hPath.joinedIn _ hdI _ hdJ
  let K := (closure i.val.region ∪ range p) ∪ closure j.val.region
  have hK : IsCompact K := (i.val.closure_compact.union (isCompact_range p.continuous)).union j.val.closure_compact
  have hTouchI : (closure i.val.region ∩ range p).Nonempty :=
    ⟨π i.val.base, subset_closure i.val.base_mem, ⟨0,p.source⟩⟩
  have hTouchJ : ((closure i.val.region ∪ range p) ∩ closure j.val.region).Nonempty :=
    ⟨π j.val.base, Or.inr ⟨1,p.target⟩, subset_closure j.val.base_mem⟩
  have hConnK : IsConnected K := IsConnected.union hTouchJ
    (IsConnected.union hTouchI i.val.region_connected.closure (isConnected_range p.continuous))
    j.val.region_connected.closure
  have hKD : K ⊆ D := union_subset (union_subset hDi (range_subset_iff.mpr hp)) hDj
  obtain ⟨U,hKU,hU,hCU,hComp,hSign,hSmooth⟩ := exists_actual_native_smooth_connected_sign_domain l.group
    WP.External.Classical.scalarPlanarSard_actual f hf K hK hConnK
    (fun z hz => connectedComponentIn_subset S (π i.val.base) (hKD hz))
  have hiU : i.val.region ⊆ U := fun _ h => hKU (Or.inl (Or.inl (subset_closure h)))
  have hjU : j.val.region ⊆ U := fun _ h => hKU (Or.inr (subset_closure h))
  have hiMem := hiU i.val.base_mem
  have hjMem := hjU j.val.base_mem
  have hNon : ¬ IsCyclic (componentGroup l.group U i.val.base) := by
    intro h
    let := h
    exact i.val.monodromy_noncyclic (Subgroup.isCyclic_of_le (actual_componentGroup_mono l.group hiU _ i.val.base_mem))
  let k : PositiveCoreDomain Γ l f := ⟨⟨U,i.val.base,hiMem,hU,hCU,hComp,hSmooth,hNon⟩,hSign⟩
  refine ⟨k,rfl,actual_projected_original_hull_mono Γ l hiU _ i.val.base_mem,?_⟩
  exact (actual_projected_original_hull_mono Γ l hjU _ j.val.base_mem).trans (by
    change π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l U j.val.base) ⊆
      π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l U i.val.base)
    exact (actual_projected_original_hull_eq_of_basepoint Γ l U hU hCU j.val.base i.val.base hjMem hiMem).subset)

/-- Different actual sign components give disjoint projected hull interiors. -/
theorem actual_sign_core_domains_disjoint
    {f : OrbitSurface l.group → ℝ} (i j : PositiveCoreDomain Γ l f)
    (hne : connectedComponentIn {z | 0 < f z} (π i.val.base) ≠
      connectedComponentIn {z | 0 < f z} (π j.val.base)) :
    Disjoint (interior (i.val.hull Γ l)) (interior (j.val.hull Γ l)) := by
  have hD : Disjoint i.val.region j.val.region := by
    apply Set.disjoint_left.mpr
    intro z hzI hzJ
    have hi := i.closure_subset_component Γ l (subset_closure hzI)
    have hj := j.closure_subset_component Γ l (subset_closure hzJ)
    exact hne ((connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm)
  exact actual_projected_original_hull_interiors_disjoint Γ l i.val.region_open j.val.region_open hD
    i.val.base j.val.base i.val.base_mem j.val.base_mem i.val.region_connected j.val.region_connected
    i.val.closure_compact j.val.closure_compact i.val.frontier_smooth j.val.frontier_smooth
    i.val.monodromy_noncyclic j.val.monodromy_noncyclic

end WP.V5.Spectral.Classical

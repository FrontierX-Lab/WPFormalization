import Papers.WP.Proof.Geometry.ActualPantsDisjointNoncyclicCarriers
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CompactPlateau
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeSmoothExhaustion
import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy

/-! Compact carried spines can be thickened to smooth domains inside
specified original collars without changing the required inclusions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.CyclicCoordinates
open WP.V5.Local WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Stage1 WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFaces WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving.ActualOperator

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π" => OrbitSurface.projection Δ

/-- The genuine planar Sard theorem and a compact quotient cutoff give an
actual smooth connected neighbourhood inside any given original open set. -/
theorem exists_actual_smooth_connected_neighborhood {K O : Set (OrbitSurface Δ)}
    (hK : IsCompact K) (hConn : IsConnected K) (hO : IsOpen O) (hSub : K ⊆ O) :
    ∃ D : Set (OrbitSurface Δ), K ⊆ D ∧ IsOpen D ∧ IsConnected D ∧
      IsCompact (closure D) ∧ closure D ⊆ O ∧ HasNativeSmoothBoundary Δ D := by
  obtain ⟨v,_,_,hSupp,_,hOne,hDiff⟩ := exists_compact_quotient_smooth_plateau Δ hK hO hSub
  have hSmooth (z : ℍ) : ContDiffAt ℝ (⊤ : ENat) (realComplexLift Δ v) (z : ℂ) := by
    have hz := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
    let f := WP.V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift Δ (fun q => (v q : ℂ))
    have hC : ContDiffAt ℝ (⊤ : ENat) (Complex.reCLM ∘ f) (z : ℂ) :=
      Complex.reCLM.contDiff.contDiffAt.comp _ (hDiff.contDiffAt hz)
    apply hC.congr_of_eventuallyEq
    filter_upwards [hz] with a ha
    let w : ℍ := ⟨a,ha⟩
    change realComplexLift Δ v (w : ℂ) = Complex.reCLM (f (w : ℂ))
    rw [realComplexLift_projection]
    unfold f WP.V5.Task2.CriticalMoving.ActualPDE.zeroExtendedLift
    rw [dite_eq_left (show 0 < (w : ℂ).im from w.im_pos)]
    rfl
  obtain ⟨D,hKD,hD,hCD,hCompact,hClose,hNative⟩ :=
    exists_actual_native_smooth_connected_sign_domain Δ
      WP.External.Classical.scalarPlanarSard_actual v hSmooth K hK hConn
      (fun q hq => by rw [hOne q hq]; exact zero_lt_one)
  refine ⟨D,hKD,hD,hCD,hCompact,hClose.trans ?_,hNative⟩
  intro p hp
  exact hSupp (subset_closure (ne_of_gt hp))

/-- For an open original domain, its connected lift stabilizer is the
matrix image of the actual based path monodromy. -/
theorem actual_open_componentGroup_eq_path_monodromy
    (U : Set (OrbitSurface Δ)) (hU : IsOpen U) (x : ℍ) (hx : π x ∈ U) :
    componentGroup Δ U x = (subregionDeckGroup Δ U x hx).map Δ.subtype := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let O := π ⁻¹' U
  have hO : IsOpen O := hU.preimage (OrbitSurface.continuous_projection Δ)
  have hxO : x ∈ O := hx
  ext a
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hX : x ∈ connectedComponentIn O x := mem_connectedComponentIn hxO
    have hs : (fun w : ℍ => g • w) '' connectedComponentIn O x = connectedComponentIn O x := hg
    have hG : g • x ∈ connectedComponentIn O x := hs ▸ mem_image_of_mem _ hX
    have hJoined : JoinedIn O x (g • x) := by
      have hPath : IsPathConnected (connectedComponentIn O x) :=
        (hO.connectedComponentIn.isConnected_iff_isPathConnected).mp
          ⟨⟨x,hX⟩,isPreconnected_connectedComponentIn⟩
      exact (hPath.joinedIn x hX _ hG).mono (connectedComponentIn_subset _ _)
    exact ⟨g,(mem_subregionDeckGroup_iff_joinedIn Δ U x hx g).mpr hJoined,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    have hP := (mem_subregionDeckGroup_iff_joinedIn Δ U x hx g).mp hg
    have hX : x ∈ connectedComponentIn O x := mem_connectedComponentIn hxO
    let P := hP.somePath
    have hSub : range P ⊆ O := by
      rintro _ ⟨t,rfl⟩
      exact hP.somePath_mem t
    have hY : g • x ∈ connectedComponentIn O x :=
      (isPreconnected_range P.continuous).subset_connectedComponentIn ⟨0,P.source⟩ hSub
        ⟨1,P.target⟩
    exact ⟨g,mem_component_stabilizer_of_point Δ U x g x hX hY,rfl⟩

/-- Path monodromy of any compact spine stays in the actual lift
stabilizer of each original neighbourhood containing it. -/
theorem actual_path_monodromy_le_componentGroup
    {K U : Set (OrbitSurface Δ)} (hKU : K ⊆ U) (x : ℍ) (hx : π x ∈ K) :
    (subregionDeckGroup Δ K x hx).map Δ.subtype ≤ componentGroup Δ U x := by
  rintro _ ⟨g,hg,rfl⟩
  have hP := ((mem_subregionDeckGroup_iff_joinedIn Δ K x hx g).mp hg).mono (preimage_mono hKU)
  let P := hP.somePath
  have hSub : range P ⊆ π ⁻¹' U := by
    rintro _ ⟨t,rfl⟩
    exact hP.somePath_mem t
  have hY : g • x ∈ connectedComponentIn (π ⁻¹' U) x :=
    (isPreconnected_range P.continuous).subset_connectedComponentIn ⟨0,P.source⟩ hSub ⟨1,P.target⟩
  exact ⟨g,mem_component_stabilizer_of_point Δ U x g x
    (mem_connectedComponentIn (hKU hx)) hY,rfl⟩

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "E" => l.group
local notation "π₀" => OrbitSurface.projection E
local notation "μ" => OrbitSurface.area E

set_option maxHeartbeats 1000000 in
-- The two chosen relative smooth domains use the same original based monodromy.
/-- Two compact noncyclic spines carried by the same original pair of
pants cannot have disjoint open neighbourhoods which keep that carrier. -/
theorem actual_one_pants_cannot_carry_disjoint_compact_spines
    (hf : μ univ ≠ ⊤) (F : Finset (Classes.Primitive E))
    (hs : ∀ c ∈ F, InjOn (π₀ ∘ (Classes.representative E c).axis) (Ico 0 (Classes.length E c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace E c) (Classes.trace E d))
    (z : ℍ) (hz : z ∈ cutOpen E F)
    (hEuler : (OriginalBD.borderedGeometry E F z hz hf hs hd).negativeEuler = 1)
    {K₀ K₁ O₀ O₁ : Set (OrbitSurface E)} (x y : ℍ)
    (hx : π₀ x ∈ K₀) (hy : π₀ y ∈ K₁)
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hC₀ : IsConnected K₀) (hC₁ : IsConnected K₁)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (hS₀ : K₀ ⊆ O₀) (hS₁ : K₁ ⊆ O₁)
    (hN₀ : ¬ IsCyclic ((subregionDeckGroup E K₀ x hx).map l.group.subtype))
    (hN₁ : ¬ IsCyclic ((subregionDeckGroup E K₁ y hy).map l.group.subtype))
    (hM₀ : componentGroup E O₀ x ≤ pieceGroup E F z)
    (hM₁ : componentGroup E O₁ y ≤ pieceGroup E F z) :
    ¬ Disjoint O₀ O₁ := by
  intro hDis
  obtain ⟨U,hKU,hU,hUC,hUK,hUO,hUS⟩ := exists_actual_smooth_connected_neighborhood E hK₀ hC₀ hO₀ hS₀
  obtain ⟨V,hKV,hV,hVC,hVK,hVO,hVS⟩ := exists_actual_smooth_connected_neighborhood E hK₁ hC₁ hO₁ hS₁
  have hxU := hKU hx
  have hyV := hKV hy
  have hUG := actual_path_monodromy_le_componentGroup E hKU x hx
  have hVG := actual_path_monodromy_le_componentGroup E hKV y hy
  have hUn : ¬ IsCyclic (componentGroup E U x) := by
    intro h
    let : IsCyclic (componentGroup E U x) := h
    exact hN₀ (isCyclic_of_injective (Subgroup.inclusion hUG) (Subgroup.inclusion_injective hUG))
  have hVn : ¬ IsCyclic (componentGroup E V y) := by
    intro h
    let : IsCyclic (componentGroup E V y) := h
    exact hN₁ (isCyclic_of_injective (Subgroup.inclusion hVG) (Subgroup.inclusion_injective hVG))
  have hOU : U ⊆ O₀ := subset_closure.trans hUO
  have hOV : V ⊆ O₁ := subset_closure.trans hVO
  exact (actual_one_pants_cannot_carry_disjoint_noncyclic_domains Γ l hf F hs hd z hz hEuler
    x y hxU hyV hU hV hUC hVC hUK hVK hUS hVS hUn hVn
    ((WP.V5.Spectral.Classical.actual_componentGroup_mono E hOU x hxU).trans hM₀)
    ((WP.V5.Spectral.Classical.actual_componentGroup_mono E hOV y hyV).trans hM₁))
    (hDis.mono hOU hOV)

end WP.Geometry.HyperbolicModel.FiniteCut

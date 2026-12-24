import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalProjectedHullSeparation
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

/-! Two disjoint noncyclic regions cannot both carry their hulls in a
single actual original pair of pants. The pants area is only one
Gauss–Bonnet unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain RegionCompletion
open WP.V5.Local WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Spectral.Classical WP.V5.Stage1 WP.V5.Stage1.CyclicMetric

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "Δ" => l.group
local notation "π" => OrbitSurface.projection Δ
local notation "μ" => OrbitSurface.area Δ

omit [DiscreteTopology Γ] in
/-- The actual monodromy inclusion carries the entire convex hull into the
specified original cut piece, with its precise lifted placement. -/
theorem actual_projected_cut_carried_hull_subset
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (U : Set (OrbitSurface Δ)) (x : ℍ)
    (hSub : componentGroup Δ U x ≤ pieceGroup Δ F z) :
    π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l U x) ⊆ π '' pieceDomain Δ F z := by
  apply image_mono
  let G := originalDomainPSLGroup Γ l U x
  let k := originalDomainCoherentLift Γ l U x
  apply CoreCover.coreDomain_subset_invariant_convex G _ (pieceDomain_closed Δ F z)
    (pieceDomain_geodesicallyConvex Δ F z) ⟨z,subset_closure (mem_cutComponent Δ F z hz)⟩
  intro a w hw
  let b := k.equivalence.symm a
  have hb : (k.equivalence b : PSL2) • w = (b : SL(2, ℝ)) • w := CoherentLift.lift_action G k b w
  rw [k.equivalence.apply_symm_apply] at hb
  rw [hb]
  exact pieceDomain_invariant Δ F z ⟨b,hSub b.property⟩ w hw

set_option maxHeartbeats 1000000 in
-- The actual projected hulls and the genuine original Gauss–Bonnet piece share the quotient.
/-- At most one of two disjoint smooth domains can have noncyclic
monodromy carried by the same actual original pants. The neighbourhoods
may include a collar across a boundary of the pants. -/
theorem actual_one_pants_cannot_carry_disjoint_noncyclic_domains
    (hf : μ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hEuler : (OriginalBD.borderedGeometry Δ F z hz hf hs hd).negativeEuler = 1)
    {U V : Set (OrbitSurface Δ)} (x y : ℍ) (hx : π x ∈ U) (hy : π y ∈ V)
    (hU : IsOpen U) (hV : IsOpen V) (hUC : IsConnected U) (hVC : IsConnected V)
    (hUK : IsCompact (closure U)) (hVK : IsCompact (closure V))
    (hUS : HasNativeSmoothBoundary Δ U) (hVS : HasNativeSmoothBoundary Δ V)
    (hUn : ¬ IsCyclic (componentGroup Δ U x)) (hVn : ¬ IsCyclic (componentGroup Δ V y))
    (hUSub : componentGroup Δ U x ≤ pieceGroup Δ F z)
    (hVSub : componentGroup Δ V y ≤ pieceGroup Δ F z) :
    ¬ Disjoint U V := by
  intro hApart
  let A := ENNReal.ofReal (2*Real.pi)
  let B := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  let C := pieceDomain Δ F z
  let Y := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l U x)
  let Z := π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l V y)
  have hMass : μ (ambientComponentImage Δ F z) = A := by
    have h := B.gauss_bonnet
    change canonicalArea (pieceGroup Δ F z) C univ = _ at h
    rw [show B.negativeEuler = 1 from hEuler, Nat.cast_one, mul_one] at h
    exact (canonical_area_interior Δ F z hz).trans h
  have hContain : π '' C ⊆ ambientComponentImage Δ F z ∪ cutTrace Δ F := by
    rintro p ⟨w,hw,rfl⟩
    by_cases hi : w ∈ interior C
    · rw [pieceDomain_interior_eq_component Δ F z hz] at hi
      exact Or.inl ⟨w,hi,rfl⟩
    · right
      apply pieceDomain_frontier_subset_cut Δ F z hz
      exact ⟨subset_closure hw,hi⟩
  have hArea : μ (π '' C) ≤ A := by
    calc
      _ ≤ μ (ambientComponentImage Δ F z ∪ cutTrace Δ F) := measure_mono hContain
      _ ≤ μ (ambientComponentImage Δ F z) + μ (cutTrace Δ F) := measure_union_le _ _
      _ = A := by rw [hMass, MarkedCut.cutTrace_area_zero Δ F, add_zero]
  have hySub : Y ⊆ π '' C := actual_projected_cut_carried_hull_subset Γ l F z hz U x hUSub
  have hzSub : Z ⊆ π '' C := actual_projected_cut_carried_hull_subset Γ l F z hz V y hVSub
  have hDis : Disjoint (interior Y) (interior Z) :=
    actual_projected_original_hull_interiors_disjoint Γ l hU hV hApart x y hx hy
      hUC hVC hUK hVK hUS hVS hUn hVn
  obtain ⟨_,hY,n,hn,hAreaY⟩ :=
    actual_original_hull_regular_euler_area Γ l hf U x hx hU hUC hUK hUS hUn
  obtain ⟨_,hZ,m,hm,hAreaZ⟩ :=
    actual_original_hull_regular_euler_area Γ l hf V y hy hV hVC hVK hVS hVn
  have hUnit (j : ℕ) (hj : 0 < j) : A ≤ ENNReal.ofReal (2*Real.pi*(j : ℝ)) := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hj)
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hj' (by positivity : 0 ≤ 2*Real.pi)
  have hSmall : A+A ≤ A := calc
    _ ≤ μ (interior Y) + μ (interior Z) := by
      rw [hY,hZ,hAreaY,hAreaZ]
      exact add_le_add (hUnit n hn) (hUnit m hm)
    _ = μ (interior Y ∪ interior Z) := (measure_union hDis isOpen_interior.measurableSet).symm
    _ ≤ μ (π '' C) := measure_mono (union_subset (interior_subset.trans hySub)
      (interior_subset.trans hzSub))
    _ ≤ A := hArea
  have hZ' : (A+A).toReal ≤ A.toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hSmall
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top] at hZ'
  have hA' : 0 < A.toReal := by
    change 0 < (ENNReal.ofReal (2*Real.pi)).toReal
    rw [ENNReal.toReal_ofReal (by positivity)]
    positivity
  linarith

end WP.Geometry.HyperbolicModel.FiniteCut

import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.NodalComplement
import Papers.WP.Proof.Spectral.Classical.ActualCyclicDeckWitness
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeSmoothExhaustion
import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard

/-! Strict Rayleigh produces an actual noncyclic smooth domain with
relatively compact closure in one of the two strict sign regions. -/

noncomputable section
set_option autoImplicit false

open Set Function Filter MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem subregionDeckGroup_monotone
    {U V : Set (OrbitSurface Γ)} (hUV : U ⊆ V) (x : ℍ)
    (hx : OrbitSurface.projection Γ x ∈ U) :
    subregionDeckGroup Γ U x hx ≤ subregionDeckGroup Γ V x (hUV hx) := by
  intro a ha
  obtain ⟨p, hp⟩ := (mem_subregionDeckGroup_iff_joinedIn Γ U x hx a).mp ha
  exact (mem_subregionDeckGroup_iff_joinedIn Γ V x (hUV hx) a).mpr ⟨p, fun t => hUV (hp t)⟩

private theorem actual_componentGroup_not_cyclic_iff_based
    (D : Set (OrbitSurface Γ)) [LocallyPathConnectedSpace D]
    (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ D) :
    (∀ a : SL(2, ℝ), componentGroup Γ D x ≠ Subgroup.zpowers a) ↔
      ¬IsCyclic (subregionDeckGroup Γ D x hx) := by
  have hEq := subregionDeckGroup_eq_connected_stabilizer Γ D x hx
  constructor
  · intro h hCyclic
    obtain ⟨a, ha⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp hCyclic
    apply h a.val
    unfold componentGroup
    rw [← hEq, ← ha, MonoidHom.map_zpowers]
    rfl
  · intro h a he
    apply h
    have hM : (subregionDeckGroup Γ D x hx).map Γ.subtype = Subgroup.zpowers a := by
      rw [hEq, ← componentGroup, he]
    let hInj := Subgroup.subtype_injective Γ
    let e := Subgroup.equivMapOfInjective (subregionDeckGroup Γ D x hx) Γ.subtype hInj
    let : IsCyclic ((subregionDeckGroup Γ D x hx).map Γ.subtype) := hM.symm ▸ inferInstance
    exact isCyclic_of_injective e.toMonoidHom e.injective

/-- An actual real smooth strict subquarter section has a smooth compact
noncyclic domain that is wholly contained in one strict sign. -/
theorem actual_strict_quarter_has_noncyclic_smooth_sign_domain
    (u g : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hGraph : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = g (OrbitSurface.projection Γ z))
    (hReal : ∀ p, (u p).im = 0)
    (hRay : (inner ℂ (hu.2.toLp u) (hg.toLp g)).re < (1 / 4 : ℝ) * ‖hu.2.toLp u‖ ^ 2) :
    ∃ (D : Set (ActualPDE.Surface Γ)) (x : ℍ),
      OrbitSurface.projection Γ x ∈ D ∧ IsOpen D ∧ IsConnected D ∧ IsCompact (closure D) ∧
      HasNativeSmoothBoundary Γ D ∧ ¬ IsCyclic (componentGroup Γ D x) ∧
      (closure D ⊆ {p | 0 < (u p).re} ∨ closure D ⊆ {p | (u p).re < 0}) := by
  let Z := {p : ActualPDE.Surface Γ | u p = 0}
  have hCont : Continuous u := (OrbitSurface.continuous_iff Γ u).mpr
    ((hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
  have hZ : IsClosed Z := isClosed_eq hCont continuous_const
  obtain ⟨x, hx, hNon⟩ := actual_smooth_graph_nodal_complement_has_noncyclic_component Γ u g hu hg hGraph
    hReal hRay Z hZ (fun _ hp => hp)
  let U := connectedComponentIn Zᶜ (OrbitSurface.projection Γ x)
  let : LocallyPathConnectedSpace (ActualPDE.Surface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hUOpen : IsOpen U := hZ.isOpen_compl.connectedComponentIn
  let : LocallyPathConnectedSpace U := hUOpen.locallyPathConnectedSpace
  have hxU : OrbitSurface.projection Γ x ∈ U := mem_connectedComponentIn hx
  have hNonU := (actual_componentGroup_not_cyclic_iff_based Γ U x hxU).mp hNon
  obtain ⟨K, hxK, hK, hConn, hKU, hNonK⟩ :=
    actual_noncyclic_region_has_compact_noncyclic_subset Γ U x hxU hNonU
  let P : Set (ActualPDE.Surface Γ) := {p | 0 < (u p).re}
  let M : Set (ActualPDE.Surface Γ) := {p | (u p).re < 0}
  have hRe := Complex.continuous_re.comp hCont
  have hP : IsOpen P := isOpen_lt continuous_const hRe
  have hM : IsOpen M := isOpen_lt hRe continuous_const
  have hCover : K ⊆ P ∪ M := by
    intro p hp
    have hp0 : u p ≠ 0 := connectedComponentIn_subset Zᶜ _ (hKU hp)
    have hReNe : (u p).re ≠ 0 := fun h => hp0 (Complex.ext h (hReal p))
    exact (lt_or_gt_of_ne hReNe).elim (fun h => Or.inr h) (fun h => Or.inl h)
  have hDisj : Disjoint P M := Set.disjoint_left.mpr fun p hp hm =>
    (not_lt_of_ge (show 0 < (u p).re from hp).le) hm
  have hEither := hConn.isPreconnected.subset_or_subset hP hM hDisj hCover
  obtain ⟨σ, hσ, hSign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ K, 0 < σ * (u p).re := by
    rcases hEither with hPos | hNeg
    · exact ⟨1, Or.inl rfl, fun p hp => by
        simpa only [one_mul] using (show 0 < (u p).re from hPos hp)⟩
    · exact ⟨-1, Or.inr rfl, fun p hp => by
        simpa only [neg_one_mul, neg_pos] using (show (u p).re < 0 from hNeg hp)⟩
  let f (p : ActualPDE.Surface Γ) := σ * (u p).re
  have hf (z : ℍ) : ContDiffAt ℝ (⊤ : ENat) (realComplexLift Γ f) (z : ℂ) := by
    have hO := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
    have hLoc : realComplexLift Γ f =ᶠ[𝓝 (z : ℂ)] fun w =>
        σ * (ActualPDE.zeroExtendedLift Γ u w).re := by
      filter_upwards [hO] with w hw
      let y : ℍ := ⟨w, hw⟩
      change realComplexLift Γ f (y : ℂ) = σ * (ActualPDE.zeroExtendedLift Γ u (y : ℂ)).re
      rw [realComplexLift_projection]
      rw [show ActualPDE.zeroExtendedLift Γ u (y : ℂ) = u (OrbitSurface.projection Γ y)
        from dite_eq_left y.im_pos]
    have hRe := Complex.reCLM.contDiff.contDiffAt.comp (z : ℂ) (hu.1.contDiffAt hO)
    exact (ContDiffAt.const_smul σ hRe).congr_of_eventuallyEq hLoc
  obtain ⟨D, hKD, hDOpen, hDConn, hCompact, hDsign, hSmooth⟩ :=
    exists_actual_native_smooth_connected_sign_domain Γ WP.External.Classical.scalarPlanarSard_actual
      f hf K hK hConn hSign
  have hxD : OrbitSurface.projection Γ x ∈ D := hKD hxK
  let : LocallyPathConnectedSpace D := hDOpen.locallyPathConnectedSpace
  have hNotBased : ¬IsCyclic (subregionDeckGroup Γ D x hxD) := by
    intro h
    let := h
    exact hNonK (Subgroup.isCyclic_of_le (subregionDeckGroup_monotone Γ hKD x hxK))
  have hNot : ¬ IsCyclic (componentGroup Γ D x) := by
    intro h
    have hEvery := (actual_componentGroup_not_cyclic_iff_based Γ D x hxD).mpr hNotBased
    obtain ⟨a, ha⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mp h
    exact hEvery a ha.symm
  refine ⟨D, x, hxD, hDOpen, hDConn, hCompact, hSmooth, hNot, ?_⟩
  rcases hσ with hσ | hσ
  · exact Or.inl (by simpa only [f, hσ, one_mul] using hDsign)
  · exact Or.inr (by simpa only [f, hσ, neg_one_mul, neg_pos] using hDsign)

end WP.V5.Spectral.Classical

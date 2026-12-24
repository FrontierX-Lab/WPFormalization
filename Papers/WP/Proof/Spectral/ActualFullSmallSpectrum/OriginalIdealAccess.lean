import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalWallSeparation
import Papers.WP.Proof.Topology.Crosscut.JoinBoundaryPaths

/-! Ideal endpoints carried by possibly distinct deck axes can be joined
through the actual open component of the original lift. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel Axial Axial.Classification WP.Geometry.HyperbolicBoundary
open WP.V5.Stage1.CyclicMetric WP.Topology.LineDiskCompactification WP.Topology.DiskCrosscut

variable (K : Subgroup SL(2, ℝ))

/-- The individual ideal endpoints of actual axial deck elements in a fixed
original component, in a common normalized disk frame. -/
def originalComponentAxialIdealEndpoints
    (U : Set (OrbitSurface K)) (x : ℍ) (M : SL(2, ℝ)) : Set ℂ :=
  {z | ∃ (a : componentGroup K U x) (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|),
    z = axisCurve (M * conjugator a ha) 0 ∨ z = axisCurve (M * conjugator a ha) 1}

/-- Every individual ideal endpoint has a one-sided entrance path whose
positive-time points lie in the same actual lifted domain. -/
theorem original_component_access_axial_ideal_endpoint
    (U : Set (OrbitSurface K)) (x : ℍ)
    (hU : IsOpen U) (hx : OrbitSurface.projection K x ∈ U)
    (M : SL(2, ℝ)) {z : ℂ} (hz : z ∈ originalComponentAxialIdealEndpoints K U x M) :
    let D := (fun y : ℍ => cayley (M • y)) '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    ∃ p ∈ D, ∃ a : Path z p, ∀ t : unitInterval, 0 < t → a t ∈ D := by
  intro D
  obtain ⟨a, ha, hz⟩ := hz
  obtain ⟨F, hF, hFU⟩ := original_component_carries_periodic_path K U x hU hx a
  let P := M * conjugator a ha
  let C := periodicDiskCurve a ha F P
  let s := axisCurve P 0
  let t := axisCurve P 1
  have hBot : Tendsto C atBot (𝓝 s) := periodicDiskCurve_atBot a ha F P hF
  have hTop : Tendsto C atTop (𝓝 t) := periodicDiskCurve_atTop a ha F P hF
  let f := intervalCurveBetween C s t hBot hTop
  let p : Path s t := ⟨f, intervalCurveBetween_zero C s t hBot hTop,
    intervalCurveBetween_one C s t hBot hTop⟩
  have hp (i : unitInterval) (hi : i ∈ Ioo (0 : unitInterval) 1) : p i ∈ D := by
    let r := lineParameter i.val
    have he : p i = C r := intervalCurveBetween_on_interior C s t hBot hTop i hi
    rw [he]
    have hEq : C r = cayley (M • F r) := by
      change cayley (P • normalizedCurve a ha F r) = cayley (M • F r)
      simp only [P, normalizedCurve, mul_smul, smul_inv_smul]
    exact ⟨F r, hFU (mem_range_self r), hEq.symm⟩
  rcases hz with he | he
  · change z = s at he
    rw [he]
    exact exists_entering_path_from_interior_path p hp
  · change z = t at he
    rw [he]
    apply exists_entering_path_from_interior_path p.symm
    intro i hi
    rw [Path.symm_apply]
    apply hp
    constructor
    · change 0 < 1 - (i : ℝ)
      exact sub_pos.mpr hi.2
    · change 1 - (i : ℝ) < 1
      exact sub_lt_self _ hi.1

/-- A pair of ideal endpoints of the same actual lifted component can be
joined through that component even when supported by different deck axes. -/
theorem original_component_path_between_axial_ideal_endpoints
    (U : Set (OrbitSurface K)) (x : ℍ)
    (hU : IsOpen U) (hx : OrbitSurface.projection K x ∈ U)
    (M : SL(2, ℝ)) {z w : ℂ}
    (hz : z ∈ originalComponentAxialIdealEndpoints K U x M)
    (hw : w ∈ originalComponentAxialIdealEndpoints K U x M) :
    let D := (fun y : ℍ => cayley (M • y)) '' connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x
    ∃ p : Path z w, ∀ t ∈ Ioo (0 : unitInterval) 1, p t ∈ D := by
  intro D
  obtain ⟨p, _, a, ha⟩ := original_component_access_axial_ideal_endpoint K U x hU hx M hz
  obtain ⟨q, _, b, hb⟩ := original_component_access_axial_ideal_endpoint K U x hU hx M hw
  have hOpen : IsOpen (connectedComponentIn (OrbitSurface.projection K ⁻¹' U) x) :=
    (hU.preimage (OrbitSurface.continuous_projection K)).connectedComponentIn
  have hConn := (hOpen.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr hx)
  have hCont : Continuous (fun y : ℍ => cayley (M • y)) :=
    continuous_cayley.comp (continuous_const_smul M)
  exact exists_path_inside_between_accessible_endpoints (hConn.image hCont) a b ha hb

/-- Alternating carried ideal endpoints force an intersection of the original
open domains, including when the second lift is translated by a deck element. -/
theorem original_disjoint_components_no_alternating_translated_axial_ideal_endpoints
    {U V : Set (OrbitSurface K)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (x y : ℍ) (hx : OrbitSurface.projection K x ∈ U)
    (hy : OrbitSurface.projection K y ∈ V)
    (M : SL(2, ℝ)) (g : K) {v w : ℂ}
    (hu0 : (-1 : ℂ) ∈ originalComponentAxialIdealEndpoints K U x M)
    (hu1 : (1 : ℂ) ∈ originalComponentAxialIdealEndpoints K U x M)
    (hv : v ∈ originalComponentAxialIdealEndpoints K V y (M * g.val))
    (hw : w ∈ originalComponentAxialIdealEndpoints K V y (M * g.val)) :
    ¬ v.im * w.im < 0 := by
  intro hCross
  obtain ⟨A, hA⟩ := original_component_path_between_axial_ideal_endpoints K U x hU hx M hu0 hu1
  obtain ⟨B, hB⟩ := original_component_path_between_axial_ideal_endpoints K V y hV hy (M * g.val) hv hw
  have hNorm {D : Set (OrbitSurface K)} (N : SL(2, ℝ)) (z : ℍ) {p : ℂ}
      (hp : p ∈ originalComponentAxialIdealEndpoints K D z N) : ‖p‖ = 1 := by
    obtain ⟨a, ha, he | he⟩ := hp
    · rw [he]
      exact axisCurve_norm_eq_one_of_endpoint (N * conjugator a ha) 0 (Or.inl rfl)
    · rw [he]
      exact axisCurve_norm_eq_one_of_endpoint (N * conjugator a ha) 1 (Or.inr rfl)
  have hInterior {D : Set (OrbitSurface K)} (N : SL(2, ℝ)) (z : ℍ) {p : ℂ}
      (hp : p ∈ (fun t : ℍ => cayley (N • t)) '' connectedComponentIn
        (OrbitSurface.projection K ⁻¹' D) z) : ‖p‖ < 1 := by
    obtain ⟨u, _, rfl⟩ := hp
    exact cayley_norm_lt_one (N • u)
  obtain ⟨u, hu, v, hv', hEq⟩ := unitDisk_continuous_crossing A.toContinuousMap B.toContinuousMap
    A.source A.target (fun t ht => hInterior M x (hA t ht)) (fun t ht => hInterior (M * g.val) y (hB t ht))
    (by simpa only [Path.coe_toContinuousMap, B.source] using hNorm (M * g.val) y hv)
    (by simpa only [Path.coe_toContinuousMap, B.target] using hNorm (M * g.val) y hw)
    (by simpa only [Path.coe_toContinuousMap, B.source, B.target] using hCross)
  obtain ⟨p, hp, hpEq⟩ := hA u hu
  obtain ⟨q, hq, hqEq⟩ := hB v hv'
  have hCayley : cayley (M • p) = cayley (M • (g.val • q)) := by
    simpa only [mul_smul] using hpEq.trans (hEq.trans hqEq.symm)
  have hSL := cayleyHomeomorph.injective (Subtype.ext hCayley)
  have he := (MulAction.injective M) hSL
  have hProjection : OrbitSurface.projection K p = OrbitSurface.projection K q :=
    (congrArg (OrbitSurface.projection K) he).trans (OrbitSurface.projection_smul K g q)
  exact (Set.disjoint_left.mp hUV) (connectedComponentIn_subset _ x hp)
    (hProjection.symm ▸ connectedComponentIn_subset (OrbitSurface.projection K ⁻¹' V) y hq)

/-- Alternating carried ideal endpoints force an intersection of the original
open domains in a common frame. -/
theorem original_disjoint_components_no_alternating_axial_ideal_endpoints
    {U V : Set (OrbitSurface K)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (x y : ℍ) (hx : OrbitSurface.projection K x ∈ U)
    (hy : OrbitSurface.projection K y ∈ V)
    (M : SL(2, ℝ)) {v w : ℂ}
    (hu0 : (-1 : ℂ) ∈ originalComponentAxialIdealEndpoints K U x M)
    (hu1 : (1 : ℂ) ∈ originalComponentAxialIdealEndpoints K U x M)
    (hv : v ∈ originalComponentAxialIdealEndpoints K V y M)
    (hw : w ∈ originalComponentAxialIdealEndpoints K V y M) :
    ¬ v.im * w.im < 0 := by
  simpa only [Subgroup.coe_one, mul_one] using
    original_disjoint_components_no_alternating_translated_axial_ideal_endpoints K hU hV hUV
      x y hx hy M 1 hu0 hu1 (by simpa only [Subgroup.coe_one, mul_one] using hv)
      (by simpa only [Subgroup.coe_one, mul_one] using hw)

end WP.V5.Local.ConformalWitness.AnchoredHull

import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWallTubeGeometry
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars

/-! At arbitrary positive boundary length, the standard actual collar
extends the same complete exterior funnel in its primitive cyclic model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge Axial Classification
open WP.Geometry.HyperbolicCollar WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.FiniteCut

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (r : ℝ) (hr : r ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))

include hInv hc hconv hgeo ho hOne hPrim hi hr in
/-- The same literal cyclic subgroup describes every fibre of the full
actual exterior together with any standard metric subcollar of its waist. -/
theorem actual_attached_standard_waist_fibres :
    let V := wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < r}
    ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ n : ℤ, (γ : SL(2, ℝ)) ^ n • x = y := by
  dsimp only
  let u := primitiveAxis Γ γ hγ hPrim
  let W := wallOutside C o ho i
  let D := {x : ℍ | infDist x i.val < r}
  have hU : range u.axis = i.val := hi
  have hSimple := primitiveLoop_simple_of_period_inj Γ u
    (boundary_axis_injOn Γ C hInv hgeo u (hU.symm ▸ i.property.choose_spec.2))
  have hEnd : primitiveLift Γ u 1 = (γ : SL(2, ℝ)) • primitiveLift Γ u 0 := by
    change u.axis ((1 : unitInterval).val * u.period) =
      (γ : SL(2, ℝ)) • u.axis ((0 : unitInterval).val * u.period)
    change u.axis (1 * u.period) = (γ : SL(2, ℝ)) • u.axis (0 * u.period)
    rw [one_mul,zero_mul]
    change hyperbolicAxis γ hγ (translationLength (γ : SL(2, ℝ))) =
      (γ : SL(2, ℝ)) • hyperbolicAxis γ hγ 0
    rw [hyperbolicAxis_translates,zero_add]
  have hPower (g : Γ) (z : ℍ) (hz : z ∈ D) (hg : (g : SL(2, ℝ)) • z ∈ D) :
      ∃ n : ℤ, g = γ ^ n := by
    apply simple_lift_collar_identification_is_power Γ (primitiveLoop Γ u) hSimple
      (primitiveLift Γ u) (fun _ => rfl) γ hEnd hγ g z
    · rw [hi]
      exact hz.trans_le hr
    · rw [hi]
      exact hg.trans_le hr
  have hOutside (z : ℍ) (hz : z ∈ D) (hzC : z ∉ C) : z ∈ W := by
    obtain ⟨j,hj⟩ := outside_covered_by_walls C hc hgeo o ho z hzC
    obtain ⟨g,hg⟩ := unique_actual_wall_is_translate Γ C hInv hc hconv hgeo o ho hOne i j
    have hDist : infDist z j.val ≤ infDist z i.val := by
      apply (le_infDist (by rw [← hi]; exact range_nonempty _)).mpr
      intro q hq
      have hp := hc.frontier_subset (i.property.choose_spec.2 hq)
      exact infDist_wall_le_dist_of_crossing C o ho j hj (
        fun h => disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho j) h hp)
    have hx : (g : SL(2, ℝ))⁻¹ • z ∈ D := by
      have h := Metric.infDist_image (isometry_smul ℍ (g : SL(2, ℝ)))
        (x := (g : SL(2, ℝ))⁻¹ • z) (t := i.val)
      rw [smul_inv_smul] at h
      change infDist z (wallTranslate Γ C hInv g i).val = _ at h
      rw [hg] at h
      change infDist ((g : SL(2, ℝ))⁻¹ • z) i.val < r
      rw [← h]
      exact hDist.trans_lt hz
    obtain ⟨n,hn⟩ := hPower g ((g : SL(2, ℝ))⁻¹ • z) hx
      (by simpa only [smul_inv_smul] using hz)
    have hEq : j = i := hg.symm.trans (by
      rw [hn]
      exact actual_wallTranslate_primitive_power Γ C hInv γ hγ i hi n)
    change z ∈ wallOutside C o ho i
    simpa only [hEq] using hj
  have hNot (z : ℍ) (hz : z ∈ W) : z ∉ C :=
    disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hz
  intro x hx y hy he
  have hSame : x ∈ C ↔ y ∈ C := by
    rw [← preimage_imageDomain Γ C hInv]
    exact (congrArg (fun z => z ∈ imageDomain Γ C) he).to_iff
  have hOut (hxW : x ∈ W) (hyW : y ∈ W) : ∃ n : ℤ, (γ : SL(2, ℝ)) ^ n • x = y := by
    obtain ⟨n,hn⟩ :=
      (wallOutside_projection_eq_iff_zpower C o ho Γ hInv hc hconv hgeo i u hU hxW hyW).mp he
    exact ⟨n,by simpa only [u,primitiveAxis,MulEquiv.symm_apply_apply] using hn⟩
  change x ∈ W ∨ x ∈ D at hx
  change y ∈ W ∨ y ∈ D at hy
  rcases hx with hxW | hxD <;> rcases hy with hyW | hyD
  · exact hOut hxW hyW
  · exact hOut hxW (hOutside y hyD (hNot x hxW ∘ hSame.mpr))
  · exact hOut (hOutside x hxD (hNot y hyW ∘ hSame.mp)) hyW
  · obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp he
    change (g : SL(2, ℝ)) • x = y at hg
    obtain ⟨n,hn⟩ := hPower g x hxD (hg.symm ▸ hyD)
    exact ⟨n,by simpa only [hn,Subgroup.coe_zpow] using hg⟩

include hInv hc hconv hgeo ho hOne hPrim hi hr in
/-- The original area on the complete attached standard end is exactly
the restriction of the actual cyclic model area at every positive length. -/
theorem actual_attached_standard_waist_measurePreserving :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let hHG : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hHG
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hHG
    let V := wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < r}
    MeasurePreserving (SubgroupLoops.inclusion H Γ hHG)
      ((OrbitSurface.area H).restrict (OrbitSurface.projection H '' V))
      ((OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' V)) := by
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let hHG : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hHG
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hHG
  let V := wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < r}
  have hOpen : IsOpen V := (isOpen_wallOutside C o ho i).union
    (isOpen_lt (continuous_infDist_pt _) continuous_const)
  have hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V := by
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H x z).mp he
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
      have hp := actual_wallTranslate_primitive_power Γ C hInv γ hγ i hi n
      change (g : SL(2, ℝ)) • x = z at hg
      rw [← hg,← hn]
      rcases hx with h | h
      · left
        have hf := wallOutside_covariant Γ C hInv hconv o ho (γ ^ n) i x
        rw [hp,Subgroup.coe_zpow] at hf
        exact hf.mpr h
      · right
        have hf := Metric.infDist_image (isometry_smul ℍ ((γ : SL(2, ℝ)) ^ n))
          (x := x) (t := i.val)
        have hI := congrArg Subtype.val hp
        change (fun y : ℍ => ((γ ^ n : Γ) : SL(2, ℝ)) • y) '' i.val = i.val at hI
        rw [Subgroup.coe_zpow] at hI
        rw [hI] at hf
        change infDist (((γ : SL(2, ℝ)) ^ n) • x) i.val < r
        rwa [hf]
    · exact fun hz => ⟨z,hz,rfl⟩
  apply end_inclusion_measurePreserving H Γ hHG V hOpen hSat
  intro x hx y hy he
  obtain ⟨n,hn⟩ := actual_attached_standard_waist_fibres Γ C hInv hc hconv hgeo o ho hOne
    γ hγ hPrim i hi r hr x hx y hy he
  exact (OrbitSurface.projection_eq_iff H x y).mpr
    ⟨⟨(γ : SL(2, ℝ)) ^ n,Subgroup.zpow_mem_zpowers _ _⟩,hn⟩

end WP.V5.Spectral.SchulzeExact

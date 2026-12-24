import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWallTubeGeometry
import Papers.WP.Proof.Geometry.ParabolicNormalizer

/-! The full original outer funnel and the narrow retained collar of the
same wall form one open measured part of the original cyclic model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original hyperbolic displacement image avoids the entire original
parabolic small-displacement locus at the same small threshold. -/
theorem actual_narrow_hyperbolic_end_disjoint_parabolic_thin
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ε : ℝ) (hε : ε ≤ 1 / 4) :
    Disjoint (OrbitSurface.projection Γ '' displacementRegion γ ε) (parabolicThinPart Γ ε) := by
  apply disjoint_left.mpr
  rintro p ⟨x,hx,rfl⟩ ⟨y,hy,b,hb,hTrace,hMove⟩
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp hy
  let β := g * b * g⁻¹
  have hβ : β ≠ 1 := by
    intro h
    apply hb
    calc
      b = g⁻¹ * β * g := by unfold β; group
      _ = 1 := by rw [h,mul_one,inv_mul_cancel]
  have hβTrace : |Matrix.trace (β : SL(2, ℝ)).val| = 2 := by
    change |Matrix.trace ((g : SL(2, ℝ)) * (b : SL(2, ℝ)) * (g : SL(2, ℝ))⁻¹).val| = 2
    rw [trace_conjugate,hTrace]
  have hβDist : dist x ((β : SL(2, ℝ)) • x) < 1 / 2 := by
    change (g : SL(2, ℝ)) • y = x at hg
    rw [← hg]
    change dist ((g : SL(2, ℝ)) • y)
      (((g : SL(2, ℝ)) * (b : SL(2, ℝ)) * (g : SL(2, ℝ))⁻¹) • ((g : SL(2, ℝ)) • y)) < _
    simp only [mul_smul,inv_smul_smul,(isometry_smul ℍ (g : SL(2, ℝ))).dist_eq]
    exact hMove.trans_le (by linarith)
  have hγDist : dist x ((γ : SL(2, ℝ)) • x) < 1 / 2 :=
    (show dist x ((γ : SL(2, ℝ)) • x) < 2 * ε from hx).trans_le (by linarith)
  have hComm := deck_commute_of_small_displacement Γ γ β x hγDist hβDist
  apply not_commute_conjugate_parabolic_hyperbolic Γ γ β hγ hβTrace hβ
  have hEq : γ * β * γ⁻¹ = β := by rw [hComm.eq,mul_assoc,mul_inv_cancel,mul_one]
  rw [hEq]

variable
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (ε : ℝ) (hε : ε ≤ 1 / 4)

include hInv hc hconv hgeo hOne hPrim hi hε in
/-- The larger end still has exactly the original cyclic fibres. -/
theorem actual_extended_waist_end_fibres :
    let V := wallOutside C o ho i ∪ displacementRegion γ ε
    ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ n : ℤ, (γ : SL(2, ℝ)) ^ n • x = y := by
  dsimp only
  let W := wallOutside C o ho i
  let D := displacementRegion γ ε
  let u := primitiveAxis Γ γ hγ hPrim
  intro x hx y hy he
  have hW (z : ℍ) (hz : z ∈ D) (hzC : z ∉ C) : z ∈ W :=
    actual_narrow_waist_tube_outside_eq Γ C hInv hc hconv hgeo o ho hOne γ hγ hPrim i hi ε hε hz hzC
  have hNot (z : ℍ) (hz : z ∈ W) : z ∉ C :=
    disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hz
  have hCore : x ∈ C ↔ y ∈ C := by
    rw [← preimage_imageDomain Γ C hInv]
    exact congrArg (fun z => z ∈ imageDomain Γ C) he |>.to_iff
  have hOut (hxW : x ∈ W) (hyW : y ∈ W) : ∃ n : ℤ, (γ : SL(2, ℝ)) ^ n • x = y := by
    have hU : range u.axis = i.val := hi
    obtain ⟨n,hn⟩ :=
      (wallOutside_projection_eq_iff_zpower C o ho Γ hInv hc hconv hgeo i u hU hxW hyW).mp he
    refine ⟨n,?_⟩
    simpa only [u,primitiveAxis,MulEquiv.symm_apply_apply] using hn
  change x ∈ W ∨ x ∈ D at hx
  change y ∈ W ∨ y ∈ D at hy
  rcases hx with hxW | hxD <;> rcases hy with hyW | hyD
  · exact hOut hxW hyW
  · exact hOut hxW (hW y hyD (fun hyC => hNot x hxW (hCore.mpr hyC)))
  · exact hOut (hW x hxD (fun hxC => hNot y hyW (hCore.mp hxC))) hyW
  · obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp he
    change (g : SL(2, ℝ)) • x = y at hg
    obtain ⟨n,hn⟩ := hyperbolic_displacement_identification_is_power Γ γ hγ hPrim ε hε g x hxD (
      (hg.symm ▸ hyD))
    exact ⟨n,by simpa only [hn,Subgroup.coe_zpow] using hg⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
include hInv hconv hi in
/-- Every genuine period power preserves the full attached region. -/
theorem actual_extended_waist_end_saturated
    (n : ℤ) (z : ℍ) :
    (γ : SL(2, ℝ)) ^ n • z ∈ wallOutside C o ho i ∪ displacementRegion γ ε ↔
      z ∈ wallOutside C o ho i ∪ displacementRegion γ ε := by
  have hW := wallOutside_covariant Γ C hInv hconv o ho (γ ^ n) i z
  rw [actual_wallTranslate_primitive_power Γ C hInv γ hγ i hi n,Subgroup.coe_zpow] at hW
  exact or_congr hW (zpow_mem_displacementRegion γ ε n z)

include hInv hc hconv hgeo hOne hPrim hi hε in
/-- The literal cyclic quotient realizes the whole enlarged end, its actual
hyperbolic measure, and its disjointness from the original ordinary cusp caps. -/
theorem actual_extended_waist_end_measurePreserving
    (hCusps : parabolicThinPart Γ ε ⊆ imageDomain Γ C) :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
    let V := wallOutside C o ho i ∪ displacementRegion γ ε
    MeasurePreserving (SubgroupLoops.inclusion H Γ hH)
      ((OrbitSurface.area H).restrict (OrbitSurface.projection H '' V))
      ((OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' V)) ∧
      Disjoint (OrbitSurface.projection Γ '' V) (parabolicThinPart Γ ε) := by
  let H := Subgroup.zpowers (γ : SL(2, ℝ))
  let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
  let V := wallOutside C o ho i ∪ displacementRegion γ ε
  have hOpen : IsOpen V :=
    (isOpen_wallOutside C o ho i).union (isOpen_displacementRegion γ ε)
  have hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V := by
    ext z
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H x z).mp he
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
      change (g : SL(2, ℝ)) • x = z at hg
      rw [← hg,← hn]
      exact (actual_extended_waist_end_saturated Γ C hInv hconv o ho γ hγ i hi ε n x).mpr hx
    · exact fun hz => ⟨z,hz,rfl⟩
  refine ⟨end_inclusion_measurePreserving H Γ hH V hOpen hSat ?_,?_⟩
  · intro x hx y hy he
    obtain ⟨n,hn⟩ := actual_extended_waist_end_fibres Γ C hInv hc hconv hgeo o ho hOne
      γ hγ hPrim i hi ε hε x hx y hy he
    exact (OrbitSurface.projection_eq_iff H x y).mpr
      ⟨⟨(γ : SL(2, ℝ)) ^ n,Subgroup.zpow_mem_zpowers _ _⟩,hn⟩
  · rw [image_union]
    refine disjoint_union_left.mpr
      ⟨?_,actual_narrow_hyperbolic_end_disjoint_parabolic_thin Γ γ hγ ε hε⟩
    rw [image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i]
    exact disjoint_compl_left.mono_right hCusps

end WP.V5.Spectral.SchulzeExact

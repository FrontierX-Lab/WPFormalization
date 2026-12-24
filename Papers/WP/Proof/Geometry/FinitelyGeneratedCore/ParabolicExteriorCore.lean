import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.HyperbolicExteriorCore
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndParabolic

/-! An original parabolic exterior is compact after the actual cusp cutoff. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCompactCore

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (l : SL2Lift Γ) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
variable (γ : l.group)
local notation "H" => Subgroup.zpowers (γ : SL(2, ℝ))

/-- The common original cusp cutoff makes the core intersection with a
parabolic exterior compact in its literal cyclic quotient. The low
flaring tail cannot lie in the exterior, since that would force the
whole original orbit into a positive-height horoball. -/
theorem parabolic_exterior_truncated_core_isCompact
    [DiscreteTopology (Subgroup.zpowers (γ : SL(2, ℝ)))]
    [IsCancelSMul (Subgroup.zpowers (γ : SL(2, ℝ))) ℍ]
    (hnc : ¬ IsCyclic Γ) (hγ : γ ≠ 1) (hTrace : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (o : ℍ) (U : Set ℍ)
    (hU : IsClosed U) (hInv : Invariant H U)
    (hOrbit : ∀ g : Γ, g • o ∉ U)
    (hFront : IsCompact (frontier (imageDomain H U))) (ε : ℝ) (hε : 0 < ε) :
    IsCompact (imageDomain H
      ((U ∩ coreDomain Γ) \ (OrbitSurface.projection l.group ⁻¹' parabolicThinPart l.group ε))) := by
  let w := AddCircle.homeomorphAddCircle q |q| hq (abs_ne_zero.mpr hq)
  let e := (parabolicQuotientHomeomorph P (γ : SL(2, ℝ)) q hform).trans
    ((Homeomorph.prodComm (AddCircle q) ℝ).trans (Homeomorph.prodCongr (Homeomorph.refl ℝ) w))
  let : Fact (0 < |q|) := ⟨abs_pos.mpr hq⟩
  let A := e '' imageDomain H U
  let T := OrbitSurface.projection l.group ⁻¹' parabolicThinPart l.group ε
  let C := e '' imageDomain H ((U ∩ coreDomain Γ) \ T)
  have hA : IsClosed A := e.isClosedMap _ (imageDomain_closed H U hInv hU)
  have hAF : IsCompact (frontier A) :=
    e.image_frontier _ ▸ hFront.image e.continuous
  have hI : H ≤ l.group := Subgroup.zpowers_le.mpr γ.property
  have hCoreInv : Invariant H (coreDomain Γ) :=
    fun η z hz => core_invariant Γ l ⟨η.val,hI η.property⟩ z hz
  have hCI : Invariant H ((U ∩ coreDomain Γ) \ T) := by
    intro η z hz
    refine ⟨⟨hInv η z hz.1.1,hCoreInv η z hz.1.2⟩,?_⟩
    intro hZ
    apply hz.2
    change OrbitSurface.projection l.group (η • z) ∈ parabolicThinPart l.group ε at hZ
    let g : l.group := ⟨η.val,hI η.property⟩
    change OrbitSurface.projection l.group (g • z) ∈ parabolicThinPart l.group ε at hZ
    rwa [OrbitSurface.projection_smul l.group g z] at hZ
  have hTC : IsOpen T :=
    (isOpen_parabolicThinPart l.group ε).preimage (OrbitSurface.continuous_projection l.group)
  have hC : IsClosed C := e.isClosedMap _
    (imageDomain_closed H _ hCI ((hU.inter (coreDomain_closed Γ)).sdiff hTC))
  obtain ⟨R,_,_,hNeg⟩ := closed_cylindrical_region_tail_dichotomy hA hAF
  let W := Real.log (|q| / (2 * Real.sinh ε))
  have hCoord (z : ℍ) : (e (OrbitSurface.projection H z)).1 =
      Real.log (P⁻¹ • z).im := rfl
  have hUnpack {z : ℍ} (hz : e (OrbitSurface.projection H z) ∈ A) : z ∈ U := by
    obtain ⟨p,hp,h⟩ := hz
    have hZ : z ∈ OrbitSurface.projection H ⁻¹' imageDomain H U := by
      change OrbitSurface.projection H z ∈ imageDomain H U
      rwa [←e.injective h]
    rwa [preimage_imageDomain H U hInv] at hZ
  have hNegDis : Disjoint (Iio (-R) ×ˢ (univ : Set (AddCircle |q|))) A := by
    rcases hNeg with h | h
    · obtain ⟨g,hg⟩ := original_orbit_not_contained_in_high_horoball Γ l hnc o P
        (Real.exp_pos (-R))
      have hgLog := (Real.log_lt_log_iff (P⁻¹ • (g • o)).im_pos (Real.exp_pos (-R))).mpr hg
      rw [Real.log_exp] at hgLog
      have hMem : e (OrbitSurface.projection H (g • o)) ∈ Iio (-R) ×ˢ (univ : Set (AddCircle |q|)) :=
        ⟨by rwa [mem_Iio,hCoord],mem_univ _⟩
      exact (hOrbit g (hUnpack (h hMem))).elim
    · exact h
  have hBand : IsCompact (Icc (-R) W ×ˢ (univ : Set (AddCircle |q|))) :=
    isCompact_Icc.prod isCompact_univ
  apply e.isEmbedding.isCompact_iff.mpr
  refine hBand.of_isClosed_subset hC ?_
  rintro _ ⟨_,⟨z,⟨⟨hzU,hzC⟩,hzT⟩,rfl⟩,rfl⟩
  have hL : -R ≤ (e (OrbitSurface.projection H z)).1 := by
    apply le_of_not_gt
    intro h
    exact hNegDis.le_bot ⟨⟨h,mem_univ _⟩,⟨OrbitSurface.projection H z,⟨z,hzU,rfl⟩,rfl⟩⟩
  have hR : (e (OrbitSurface.projection H z)).1 ≤ W := by
    apply le_of_not_gt
    intro h
    have hHeight : W < Real.log (P⁻¹ • z).im := hCoord z ▸ h
    have hDisp : z ∈ displacementRegion (γ : SL(2, ℝ)) ε :=
      (displacementRegion_coordinate_height P γ q hform hq ε hε z).mpr hHeight
    exact hzT ⟨z,rfl,γ,hγ,hTrace,hDisp⟩
  exact ⟨⟨hL,hR⟩,mem_univ _⟩

end WP.V5.Stage1.FGCore

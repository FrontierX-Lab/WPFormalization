import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.OriginalCoreOrbitBounds
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndHyperbolic

/-! The original axis hull has compact intersection with an actual hyperbolic exterior. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.Classification

/-- Away from a compact middle band, each full coordinate end of a
cylinder is wholly inside or wholly outside a closed region with
compact frontier. -/
theorem closed_cylindrical_region_tail_dichotomy
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {A : Set (ℝ × Y)} (hA : IsClosed A) (hFront : IsCompact (frontier A)) :
    ∃ R : ℝ, 0 < R ∧
      ((Ioi R ×ˢ (univ : Set Y)) ⊆ A ∨ Disjoint (Ioi R ×ˢ (univ : Set Y)) A) ∧
      ((Iio (-R) ×ˢ (univ : Set Y)) ⊆ A ∨ Disjoint (Iio (-R) ×ˢ (univ : Set Y)) A) := by
  have hF := hFront.image (continuous_fst : Continuous (Prod.fst : ℝ × Y → ℝ))
  obtain ⟨u,hu⟩ := hF.bddAbove
  obtain ⟨l,hl⟩ := hF.bddBelow
  let R := max (|u| + 1) (|l| + 1)
  have hR : 0 < R := (by positivity : 0 < |u| + 1).trans_le (le_max_left _ _)
  have hBounds (z : ℝ × Y) (hz : z ∈ frontier A) : -R ≤ z.1 ∧ z.1 ≤ R := by
    have hm : z.1 ∈ Prod.fst '' frontier A := mem_image_of_mem _ hz
    exact ⟨by linarith only [hl hm,neg_abs_le l,le_max_right (|u|+1) (|l|+1)],
      by linarith only [hu hm,le_abs_self u,le_max_left (|u|+1) (|l|+1)]⟩
  have hCase (E : Set (ℝ × Y)) (hE : IsPreconnected E) (hD : Disjoint E (frontier A)) :
      E ⊆ A ∨ Disjoint E A := by
    have hSub : E ⊆ interior A ∪ Aᶜ := by
      intro z hz
      by_cases h : z ∈ A
      · refine Or.inl ?_
        by_contra hInt
        have hFrontZ : z ∈ frontier A := (hA.frontier_eq).symm ▸ ⟨h,hInt⟩
        exact disjoint_left.mp hD hz hFrontZ
      · exact Or.inr h
    have hIntDis : Disjoint (interior A) Aᶜ := disjoint_compl_right.mono_left interior_subset
    rcases hE.subset_or_subset isOpen_interior hA.isOpen_compl hIntDis hSub with h | h
    · exact Or.inl (h.trans interior_subset)
    · exact Or.inr (disjoint_left.mpr fun z hz ha => h hz ha)
  refine ⟨R,hR,?_ ,?_⟩
  · exact hCase _ ((convex_Ioi R).isPreconnected.prod isPreconnected_univ)
      (disjoint_left.mpr fun z hz hf => hz.1.not_ge (hBounds z hf).2)
  · exact hCase _ ((convex_Iio (-R)).isPreconnected.prod isPreconnected_univ)
      (disjoint_left.mpr fun z hz hf => hz.1.not_ge (hBounds z hf).1)

variable (Γ : Subgroup PSL2) (l : SL2Lift Γ) (γ : l.group)
local notation "H" => Subgroup.zpowers (γ : SL(2, ℝ))

/-- The hyperbolic exterior cut-off uses the original orbit and the actual
cyclic quotient. Each full tail that lies outside the compact carrier
misses the original axial hull because the full orbit misses it. -/
theorem hyperbolic_exterior_core_isCompact
    [DiscreteTopology (Subgroup.zpowers (γ : SL(2, ℝ)))]
    [IsCancelSMul (Subgroup.zpowers (γ : SL(2, ℝ))) ℍ]
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (o : ℍ) (U : Set ℍ)
    (hU : IsClosed U) (hInv : Invariant H U)
    (hOrbit : ∀ g : Γ, g • o ∉ U)
    (hFront : IsCompact (frontier (imageDomain H U))) :
    IsCompact (imageDomain H (U ∩ coreDomain Γ)) := by
  let P := conjugator (γ : SL(2, ℝ)) hγ
  let e := quotientHomeomorph (γ : SL(2, ℝ)) hγ
  let L := translationLength (γ : SL(2, ℝ))
  let : Fact (0 < L) := ⟨translationLength_pos (γ : SL(2, ℝ)) hγ⟩
  let A := e '' imageDomain H U
  let C := e '' imageDomain H (U ∩ coreDomain Γ)
  have hA : IsClosed A := e.isClosedMap _ (imageDomain_closed H U hInv hU)
  have hAF : IsCompact (frontier A) :=
    e.image_frontier _ ▸ hFront.image e.continuous
  have hI : H ≤ l.group := Subgroup.zpowers_le.mpr γ.property
  have hCoreInv : Invariant H (coreDomain Γ) :=
    fun η w hw => core_invariant Γ l ⟨η.val,hI η.property⟩ w hw
  have hCI : Invariant H (U ∩ coreDomain Γ) :=
    fun η w hw => ⟨hInv η w hw.1,hCoreInv η w hw.2⟩
  have hC : IsClosed C := e.isClosedMap _
    (imageDomain_closed H _ hCI (hU.inter (coreDomain_closed Γ)))
  obtain ⟨R,hR,hPos,hNeg⟩ := closed_cylindrical_region_tail_dichotomy hA hAF
  have hCoord (z : ℍ) : (e (OrbitSurface.projection H z)).1 =
      (P⁻¹ • z).re / (P⁻¹ • z).im := rfl
  have hUnpack {z : ℍ} (hz : e (OrbitSurface.projection H z) ∈ A) : z ∈ U := by
    obtain ⟨p,hp,h⟩ := hz
    have hZ : z ∈ OrbitSurface.projection H ⁻¹' imageDomain H U := by
      change OrbitSurface.projection H z ∈ imageDomain H U
      rwa [←e.injective h]
    rwa [preimage_imageDomain H U hInv] at hZ
  have hBoundPos (z : ℍ) (hzU : z ∈ U) (hzC : z ∈ coreDomain Γ) :
      (e (OrbitSurface.projection H z)).1 ≤ R := by
    by_contra! hz
    rcases hPos with h | h
    · have hOrd (g : Γ) : (P⁻¹ • (g • o)).re ≤ R*(P⁻¹ • (g • o)).im := by
        apply (div_le_iff₀ (P⁻¹ • (g • o)).im_pos).mp
        apply le_of_not_gt
        intro he
        exact hOrbit g (hUnpack (h ⟨by rwa [mem_Ioi,hCoord],mem_univ _⟩))
      have hZ := framed_orbit_bound_holds_on_original_core Γ o P hR.le hOrd hzC
      exact hz.not_ge (hCoord z ▸ (div_le_iff₀ (P⁻¹ • z).im_pos).mpr hZ)
    · exact h.le_bot ⟨⟨hz,mem_univ _⟩,⟨OrbitSurface.projection H z,⟨z,hzU,rfl⟩,rfl⟩⟩
  have hBoundNeg (z : ℍ) (hzU : z ∈ U) (hzC : z ∈ coreDomain Γ) :
      -R ≤ (e (OrbitSurface.projection H z)).1 := by
    by_contra! hz
    rcases hNeg with h | h
    · have hOrd (g : Γ) : -(P⁻¹ • (g • o)).re ≤ R*(P⁻¹ • (g • o)).im := by
        have hLow : -R ≤ (P⁻¹ • (g • o)).re / (P⁻¹ • (g • o)).im := by
          apply le_of_not_gt
          intro he
          exact hOrbit g (hUnpack (h ⟨by rwa [mem_Iio,hCoord],mem_univ _⟩))
        have hS := (le_div_iff₀ (P⁻¹ • (g • o)).im_pos).mp hLow
        linarith
      have hZ := opposite_framed_orbit_bound_holds_on_original_core Γ o P hR.le hOrd hzC
      have hLo : -R ≤ (P⁻¹ • z).re / (P⁻¹ • z).im :=
        (le_div_iff₀ (P⁻¹ • z).im_pos).mpr (by linarith)
      exact hz.not_ge (hCoord z ▸ hLo)
    · exact h.le_bot ⟨⟨hz,mem_univ _⟩,⟨OrbitSurface.projection H z,⟨z,hzU,rfl⟩,rfl⟩⟩
  apply e.isEmbedding.isCompact_iff.mpr
  have hBand : IsCompact (Icc (-R) R ×ˢ (univ : Set (AddCircle L))) :=
    isCompact_Icc.prod isCompact_univ
  refine hBand.of_isClosed_subset hC ?_
  rintro _ ⟨_,⟨z,⟨hzU,hzC⟩,rfl⟩,rfl⟩
  exact ⟨⟨hBoundNeg z hzU hzC,hBoundPos z hzU hzC⟩,mem_univ _⟩

end WP.V5.Stage1.FGCore

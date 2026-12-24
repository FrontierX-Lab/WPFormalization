import Papers.WP.Proof.Geometry.ActualCorePI1.IntrinsicInterior
import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Presentation
import Papers.WP.Proof.Critical.ActualSupportEuler.Native
import Papers.WP.Proof.Spectral.Classical.ActualPantsFundamentalGeneration
import Papers.WP.Proof.Topology.CoreGenerator.Algebra
import Papers.WP.Proof.Topology.ActualFiniteCutUniformPrimitiveCount

/-! The Euler characteristic of a genuine cut piece whose actual interior is
the reference pair of pants. The two original meridians are transported
through the very same cut group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.FN WP.V5.Spectral.Classical
open WP.V5.Stage1 WP.Topology
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => OriginalBD.borderedGeometry Δ F z hz hf hs hd

include hz in
private theorem componentOrbitImage_eq_imageDomain_interior :
    componentOrbitImage Δ F z = imageDomain D (interior C) := by
  change OrbitSurface.projection D '' cutComponent Δ F z = OrbitSurface.projection D '' interior C
  rw [pieceDomain_interior_eq_component Δ F z hz]

/-- A genuine native pair-of-pants interior determines the Euler
characteristic of that same original bordered component. -/
theorem actual_pants_component_negativeEuler
    (e : intrinsicInterior B ≃ₜ PantsInterior) : (B).negativeEuler = 1 := by
  classical
  let X := (B).surface.Point
  let : PathConnectedSpace X := SupportEuler.native_pathConnectedSpace Δ F z hz hf hs hd
  let hInv := pieceDomain_invariant Δ F z
  let hConv := pieceDomain_geodesicallyConvex Δ F z
  have hInvI : Invariant D (interior C) := by
    intro g v hv
    let E : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
    have hSub : E '' C ⊆ C := by
      rintro _ ⟨u,hu,rfl⟩
      exact hInv g u hu
    exact interior_mono hSub (E.isOpenMap.image_interior_subset C ⟨v,hv,rfl⟩)
  let hConvI := IntrinsicCompletion.actual_geodesicallyConvex_interior C hConv
  let H := (Homeomorph.setCongr (componentOrbitImage_eq_imageDomain_interior Δ F z hz).symm).trans
    ((CorePI1.finiteCutInteriorOrbitHomeomorph Δ hf F hs hd z hz).symm.trans e)
  obtain ⟨x,hx⟩ := restrictedProjection_surjective D (interior C) (H.symm pantsInteriorBasepoint)
  have hBase : H (restrictedProjection D (interior C) x) = pantsInteriorBasepoint := by
    rw [hx,H.apply_symm_apply]
  let E₀ := CorePI1.fundamentalGroupEquiv D (interior C) hInvI hConvI x
  have E : FundamentalGroup PantsInterior pantsInteriorBasepoint ≃* Dᵐᵒᵖ := by
    rw [← hBase]
    exact (MulEquiv.ofBijective
      (FundamentalGroup.map ⟨H,H.continuous⟩ (restrictedProjection D (interior C) x))
      (CorePI1.pi1_map_homeomorph_bijective H _)).symm.trans E₀
  let x₀ := restrictedProjection D C ⟨x.val,interior_subset x.property⟩
  let E₁ := CorePI1.fundamentalGroupEquiv D C hInv hConv ⟨x.val,interior_subset x.property⟩
  obtain ⟨p,hp⟩ := CoreGenerator.rational_degree_one_loop_span X x₀
  let f := p.comp (E.trans E₁.symm).toMonoidHom
  have hSpan : Submodule.span ℚ (range fun g => (f g).toAdd) = ⊤ := by
    change Submodule.span ℚ (range ((fun u => (p u).toAdd) ∘ (E.trans E₁.symm))) = ⊤
    rw [Function.Surjective.range_comp (E.trans E₁.symm).surjective]
    exact hp
  let s : Finset (FundamentalGroup PantsInterior pantsInteriorBasepoint) :=
    {pantsInteriorLeftMeridian,pantsInteriorRightMeridian}
  have hsgen : Subgroup.closure (s : Set (FundamentalGroup PantsInterior pantsInteriorBasepoint)) = ⊤ := by
    simpa [s] using pantsInterior_meridians_generate
  have hDim : Module.finrank ℚ (RationalHomology.group X 1) ≤ 2 := (CoreGenerator.finrank_le_generator_card f hSpan s hsgen).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  let h₀Iso : RationalHomology.group X 0 ≅ ModuleCat.of ℚ ℚ :=
    asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℚ ℚ))
  have h₀ : Module.finrank ℚ (RationalHomology.group X 0) = 1 := by
    rw [h₀Iso.toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  have hEuler := OriginalBD.oldChi_eq_rawBetti Δ F z hz hf hs hd
  rw [CWCount.oldChi_eq_negativeEuler Δ F z hz hf hs hd] at hEuler
  change -((B).negativeEuler : ℤ) =
    (Module.finrank ℚ (RationalHomology.group X 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group X 1) +
      Module.finrank ℚ (RationalHomology.group X 2) at hEuler
  rw [h₀] at hEuler
  have hPos := CWCount.original_negativeEuler_pos Δ F z hz hf hs hd
  omega

end WP.V5.Local.MarkedReference

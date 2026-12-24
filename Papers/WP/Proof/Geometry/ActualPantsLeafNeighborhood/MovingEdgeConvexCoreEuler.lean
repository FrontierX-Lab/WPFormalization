import Papers.WP.Proof.Critical.ActualSupportEuler.Native
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Geometry.ActualCorePI1.Equivalence
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalHullCapBound
import Mathlib.Algebra.Group.Equiv.Opposite

/-! The compact carrier's actual convex core has controlled Euler
characteristic. Quotient area compares it with the same refined root. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.CoreDoubleSeam

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C)
  (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
  (o : ℍ) (ho : o ∈ interior C) (hB : IsCompact (boundary Γ C))
  (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)

local notation "B" => borderedGeometry Γ C hInv hClosed hConv hGeo o ho hB hArea

/-- Retain the connected H₀ term in the Euler budget of the actual core:
two genuine generators force negative Euler at most one. -/
theorem core_negativeEuler_add_one_le_generators
    (t : Finset Γ) (ht : Subgroup.closure (t : Set Γ) = ⊤) :
    (B).negativeEuler + 1 ≤ t.card := by
  classical
  obtain ⟨x,⟨q⟩⟩ : ∃ x : (B).surface.Point,
      Nonempty (FundamentalGroup (B).surface.Point x ≃* Γᵐᵒᵖ) := by
    rw [borderedGeometry_surface Γ C hInv hClosed hConv hGeo o ho hB hArea]
    exact ⟨restrictedProjection Γ C ⟨o,interior_subset ho⟩,
      ⟨CorePI1.fundamentalGroupEquiv Γ C hInv hConv ⟨o,interior_subset ho⟩⟩⟩
  let f := (MulEquiv.inv' Γ).trans q.symm
  let s := t.image f
  have hs : Subgroup.closure (s : Set (FundamentalGroup (B).surface.Point x)) = ⊤ := by
    rw [Finset.coe_image]
    change Subgroup.closure (f.toMonoidHom '' (t : Set Γ)) = ⊤
    rw [← MonoidHom.map_closure,ht,Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr f.surjective
  let E := wallEvenSL Γ C o ho
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
  let F := seamClasses Γ C hInv hClosed hConv hGeo o ho hB
  let hO := interior_subset_cutOpen Γ C hInv hClosed hConv hGeo o ho hB ho
  let hE := CoreCatalogue.even_finite_area Γ C hInv hClosed hConv hGeo o ho hArea
  let hS := seamClasses_simple Γ C hInv hClosed hConv hGeo o ho hB
  let hD := seamClasses_disjoint Γ C hInv hClosed hConv hGeo o ho hB
  let : PathConnectedSpace (FiniteCut.OriginalBD.borderedGeometry E F o hO hE hS hD).surface.Point :=
    SupportEuler.native_pathConnectedSpace E F o hO hE hS hD
  exact (CoreGenerator.native_negativeEuler_add_one_le_generators E F o hO hE hS hD x s hs).trans
    Finset.card_image_le

/-- The original refined root may be covered in several sheets by its
carrier core. Equality of the upstairs domains is sufficient to bound
the physical Euler characteristic via quotient area monotonicity. -/
theorem refined_negativeEuler_le_core_of_equal_domain
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hΔ : OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hle : Γ ≤ pieceGroup Δ F z) (heq : pieceDomain Δ F z = C) :
    (FiniteCut.OriginalBD.borderedGeometry Δ F z hz hΔ hs hd).negativeEuler ≤ (B).negativeEuler := by
  let J := pieceGroup Δ F z
  let K := pieceDomain Δ F z
  let R := FiniteCut.OriginalBD.borderedGeometry Δ F z hz hΔ hs hd
  let q := SubgroupLoops.inclusion Γ J hle
  have hImage : q '' imageDomain Γ C = imageDomain J K := by
    rw [show K = C from heq,imageDomain,imageDomain,image_image]
    rfl
  have hInv' := pieceDomain_invariant Δ F z
  have hClosed' := pieceDomain_closed Δ F z
  have hAreaLe := WP.V5.Local.ConformalWitness.AnchoredHull.actual_subgroup_quotient_area_image_le Γ J hle
    (imageDomain Γ C) (imageDomain_closed Γ C hInv hClosed).measurableSet
    (hImage.symm ▸ (imageDomain_closed J K hInv' hClosed').measurableSet)
  rw [hImage] at hAreaLe
  have hCore : (B).surface.area univ = OrbitSurface.area Γ (imageDomain Γ C) := by
    rw [borderedGeometry_surface Γ C hInv hClosed hConv hGeo o ho hB hArea]
    exact canonicalArea_univ Γ C hInv hClosed
  have hRoot : R.surface.area univ = OrbitSurface.area J (imageDomain J K) :=
    canonicalArea_univ J K hInv' hClosed'
  rw [← hCore,← hRoot,(B).gauss_bonnet,R.gauss_bonnet] at hAreaLe
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hAreaLe
  exact_mod_cast (le_of_mul_le_mul_left h (by positivity : (0:ℝ) < 2 * Real.pi))

end WP.V5.Stage1.CoreDoubleSeam

import Papers.WP.Proof.Local.BorderedSource.SameCoreSimplePrimitives
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorSimpleCatalogue
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

/-! The native marked WP model of an actual cut has exactly the original
ambient primitive classes in the physical open piece. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Local WP.V5.Local.Representation

universe u v

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Λ" => pieceGroup Δ F z
local notation "D₀" => pieceDomain Δ F z
local notation "Ω" => ambientComponentImage Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "B₀" => OriginalBD.borderedGeometry Δ F z hz hf hs hd

private theorem cut_native_trace_interior_iff (c : (B₀).curves.Primitive) :
    (B₀).curves.trace c ⊆ intrinsicInterior B₀ ↔
      ¬ Classes.trace Λ c ⊆ frontier (imageDomain Λ D₀) := by
  constructor
  · intro hI hF
    let q := curveParam B₀ c 0
    have hq : q ∈ (B₀).curves.trace c := by
      change q ∈ finiteCutTrace Δ hf F hs hd z hz c
      exact ⟨_,mem_range_self 0,rfl⟩
    have hProj := (IntrinsicBoundary.mem_intrinsicInterior Δ F z hz hf hs hd q).mp (hI hq)
    have hInt : q.val ∈ interior (imageDomain Λ D₀) :=
      (componentOrbitImage_eq_domain_interior Δ F z hz).subset hProj
    have hTrace : q.val ∈ Classes.trace Λ c :=
      (finiteCutTrace_values Δ hf F hs hd z hz c).subset ⟨q,hq,rfl⟩
    exact Set.disjoint_left.mp disjoint_interior_frontier hInt (hF hTrace)
  · intro hI q hq
    let v : InteriorCutPrimitive Δ F z := ⟨c,hI⟩
    have hAxis := interiorCutPrimitive_axis_subset Δ F z hz v
    change q ∈ finiteCutTrace Δ hf F hs hd z hz c at hq
    obtain ⟨x,hx,rfl⟩ := hq
    have hxU : x ∈ cutComponent Δ F z := by
      rw [finiteCutAxis_axis Δ hf F hs hd z hz] at hx
      exact hAxis hx
    apply (IntrinsicBoundary.mem_intrinsicInterior Δ F z hz hf hs hd _).mpr
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x
      (interior_subset (component_subset_interior_domain Δ F z hxU))]
    exact ⟨x,hxU,rfl⟩

private theorem cut_native_simple_iff (c : (B₀).curves.Primitive) :
    SimpleTrace B₀ c ↔
      InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
        (Ico 0 (Classes.length Λ c)) := by
  have hParam (t : ℝ) : (curveParam B₀ c t).val =
      OrbitSurface.projection Λ ((Classes.representative Λ c).axis t) :=
    finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
      ((finiteCutAxis Δ hf F hs hd z hz c).in_domain t)
  constructor
  · intro h s hs₀ t ht he
    exact h hs₀ ht (Subtype.ext ((hParam s).trans (he.trans (hParam t).symm)))
  · intro h s hs₀ t ht he
    exact h hs₀ ht ((hParam s).symm.trans ((congrArg Subtype.val he).trans (hParam t)))

variable {Γ : SurfaceGroup} {Y : BorderedGeometry.{u,v}}

private def nativeToCutInterior
    (Ccut : CoreCoordinateRealization Q Γ) (Cnative : CoreCoordinateRealization Y.surface Γ) :
    {c : Y.curves.Primitive // Y.curves.trace c ⊆ intrinsicInterior Y} ≃
      InteriorCutPrimitive Δ F z := by
  refine Equiv.subtypeEquiv (sameMarkedCorePrimitiveEquiv (B:=Y) (D:=B₀) Cnative Ccut) ?_
  intro c
  exact (sameMarkedCorePrimitiveEquiv_interior_iff (B:=Y) (D:=B₀) Cnative Ccut c).symm.trans
    (cut_native_trace_interior_iff Δ hf F hs hd z hz _)

/-- Exact primitive reindexing from the genuine marked WP model to the
original ambient chamber. The intermediate physical piece is the actual cut. -/
def nativeMarkedCutPrimitiveEquiv
    (Ccut : CoreCoordinateRealization Q Γ) (Cnative : CoreCoordinateRealization Y.surface Γ) :
    {c : Y.curves.Primitive // Y.curves.trace c ⊆ intrinsicInterior Y} ≃
      {d : Classes.Primitive Δ // Classes.trace Δ d ⊆ Ω} :=
  (nativeToCutInterior Δ hf F hs hd z hz Ccut Cnative).trans (interiorCutPrimitiveEquiv Δ F z hz)

/-- The reindexing preserves length, one-period simplicity, and the
literal image of the full physical trace under the same marked point map. -/
theorem nativeMarkedCutPrimitiveEquiv_geometry
    (Ccut : CoreCoordinateRealization Q Γ) (Cnative : CoreCoordinateRealization Y.surface Γ)
    (c : {c : Y.curves.Primitive // Y.curves.trace c ⊆ intrinsicInterior Y}) :
    let d := (nativeMarkedCutPrimitiveEquiv Δ hf F hs hd z hz Ccut Cnative c).val
    let p := closedPieceAmbientMap Δ F z ∘ (Ccut.point ∘ Cnative.point.symm)
    Classes.length Δ d = Y.curves.length c.val ∧
      (InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis)
        (Ico 0 (Classes.length Δ d)) ↔ SimpleTrace Y c.val) ∧
      Classes.trace Δ d = p '' Y.curves.trace c.val := by
  intro d p
  let k := nativeToCutInterior Δ hf F hs hd z hz Ccut Cnative c
  let e := interiorCutPrimitiveEquiv Δ F z hz
  have hd₀ : d = (e k).val := rfl
  have hk : k.val = sameMarkedCorePrimitiveEquiv (D:=B₀) Cnative Ccut c.val := rfl
  have hGeom := sameMarkedCorePrimitiveEquiv_length_trace (D:=B₀) Cnative Ccut c.val
  refine ⟨?_,?_,?_⟩
  · rw [hd₀,interiorCutPrimitiveEquiv_length Δ F z hz]
    change (B₀).curves.length k.val = Y.curves.length c.val
    rw [hk]
    exact hGeom.1
  · rw [hd₀]
    exact (interiorCutPrimitiveEquiv_simple_iff Δ F z hz k).trans
      ((cut_native_simple_iff Δ hf F hs hd z hz k.val).symm.trans (by
        rw [hk]
        exact sameMarkedCorePrimitiveEquiv_simple_iff (D:=B₀) Cnative Ccut c.val))
  · rw [hd₀]
    change Classes.trace Δ (interiorCutPrimitiveImage Δ F z hz k) = _
    rw [interiorCutPrimitiveImage_trace Δ F z hz, ← finiteCutTrace_ambient Δ hf F hs hd z hz k.val]
    change closedPieceAmbientMap Δ F z '' (B₀).curves.trace k.val = _
    rw [hk, hGeom.2,image_image]
    rfl

end WP.V5.Local.BorderedSource

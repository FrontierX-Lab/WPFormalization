import Papers.WP.Proof.Geometry.ActualFiniteCutEvenCanonicalTarget
import Papers.WP.Proof.Geometry.ActualEvenPrimitiveLengthTrace

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "GQ" => primitiveGeometryOfFiniteCut Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "GS" => finiteCutEvenCurves Δ hf F hs hd z hz
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz

/-- The actual original Q point inclusion into the same canonical complete E quotient. -/
def finiteCutEvenIncludePoint : (Q).Point → (S).Point := wallLeftMap Γ C z ho

/-- The actual original Geometry9 class inclusion into that same complete E primitive geometry. -/
def finiteCutEvenIncludePrimitive : (GQ).Primitive → (GS).Primitive :=
  promotePrimitiveClass Γ C hi hc hconv hgeo z ho

theorem finiteCutEvenIncludePoint_isometry :
    Isometry (finiteCutEvenIncludePoint Δ hf F hs hd z hz) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  exact wallOrbitMap_isometry Γ C z ho hi hc hconv hgeo 1
    (wallGeneratedGroup Γ C z ho).one_mem

/-- The projection equality is asserted on the actual original C, including its entire frontier. -/
theorem finiteCutEvenIncludePoint_project (x : ℍ) (hx : x ∈ C) :
    finiteCutEvenIncludePoint Δ hf F hs hd z hz ((Q).project x) = (S).project x := by
  change wallOrbitLift Γ C z ho 1 (wallGeneratedGroup Γ C z ho).one_mem
    ((Q).project x).val = OrbitSurface.projection (finiteCutEvenGroup Δ F z hz) x
  rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x hx]
  change OrbitSurface.projection _ (1 • x) = _
  rw [one_smul]
  rfl

theorem finiteCutEvenIncludePrimitive_injective :
    Function.Injective (finiteCutEvenIncludePrimitive Δ hf F hs hd z hz) :=
  promotePrimitiveClass_injective Γ C hi hc hconv hgeo z ho

theorem finiteCutEvenIncludePrimitive_length (c : (GQ).Primitive) :
    (GS).length (finiteCutEvenIncludePrimitive Δ hf F hs hd z hz c) = (GQ).length c := by
  change Classes.length (wallEvenSL Γ C z ho)
    (promotePrimitiveClass Γ C hi hc hconv hgeo z ho c) = Classes.length Γ c
  exact promotePrimitiveClass_length Γ C hi hc hconv hgeo z ho c

/-- Equality of the entire two actual trace sets, with one shared point and primitive inclusion. -/
theorem finiteCutEvenIncludePrimitive_trace (c : (GQ).Primitive) :
    (GS).trace (finiteCutEvenIncludePrimitive Δ hf F hs hd z hz c) =
      finiteCutEvenIncludePoint Δ hf F hs hd z hz '' (GQ).trace c := by
  change Classes.trace (wallEvenSL Γ C z ho)
      (promotePrimitiveClass Γ C hi hc hconv hgeo z ho c) =
    finiteCutEvenIncludePoint Δ hf F hs hd z hz ''
      ((Q).project '' range (finiteCutAxis Δ hf F hs hd z hz c).axis)
  rw [promotePrimitiveClass_whole_trace Γ C hi hc hconv hgeo z ho c,
    image_image, finiteCutAxis_axis Δ hf F hs hd z hz c]
  apply Set.EqOn.image_eq
  intro x hx
  have hxC : x ∈ C := by
    obtain ⟨t, rfl⟩ := hx
    exact (finiteCutAxis Δ hf F hs hd z hz c).in_domain t
  exact (finiteCutEvenIncludePoint_project Δ hf F hs hd z hz x hxC).symm

end WP.Geometry.HyperbolicModel.FiniteCut

import Papers.WP.Proof.Geometry.ActualFiniteCutEvenArea
import Papers.WP.Proof.Geometry.ActualPacking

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

include hz in
/-- A fixed actual original interior proof makes every later normal object use one E. -/
theorem finiteCutEvenBase : z ∈ interior C := by
  rw [pieceDomain_interior_eq_component Δ F z hz]
  exact mem_cutComponent Δ F z hz

/-- Exactly the original actual even SL subgroup, with the fixed original chamber and base point. -/
def finiteCutEvenGroup : Subgroup SL(2, ℝ) :=
  wallEvenSL Γ C z (finiteCutEvenBase Δ F z hz)

local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "ho" => finiteCutEvenBase Δ F z hz

include hs hd in
theorem finiteCutEven_discrete : DiscreteTopology E :=
  wallEvenSL_discrete Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    z ho

include hs hd in
theorem finiteCutEven_free : IsCancelSMul E ℍ :=
  wallEvenSL_free Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
    (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    z ho

include hf in
/-- Finite canonical E area is proved internally, never a new normal input. -/
theorem finiteCutEven_finite_area :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    OrbitSurface.area E univ ≠ ⊤ := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨h, hh⟩ := exists_actual_finiteCut_even_area Δ hf F hs hd z hz
  exact hh.2.1

theorem finiteCutEven_area_bound :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    OrbitSurface.area E univ ≤ 2 * (Q).area univ := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨h, hh⟩ := exists_actual_finiteCut_even_area Δ hf F hs hd z hz
  exact hh.1

/-- The unchanged canonical complete quotient, using the actual proved finite-area E. -/
def finiteCutEvenComplete : QuotientSurface := by
  letI := finiteCutEven_discrete Δ F hs hd z hz
  letI := finiteCutEven_free Δ F hs hd z hz
  exact ActualSurface.quotientSurface E (finiteCutEven_finite_area Δ hf F hs hd z hz)

/-- The actual finite-spectrum geometry on that same canonical complete quotient. -/
def finiteCutEvenCurves : PrimitiveGeometry (finiteCutEvenComplete Δ hf F hs hd z hz) := by
  letI := finiteCutEven_discrete Δ F hs hd z hz
  letI := finiteCutEven_free Δ F hs hd z hz
  exact ActualSurface.primitiveGeometryOfFiniteArea E (finiteCutEven_finite_area Δ hf F hs hd z hz)

/-- All original packing fields are jointly realized on that same complete quotient and geometry. -/
theorem finiteCutEvenPacking :
    PackingClassics (finiteCutEvenComplete Δ hf F hs hd z hz)
      (finiteCutEvenCurves Δ hf F hs hd z hz) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  exact ActualSurface.packingClassicsOfFiniteArea E (finiteCutEven_finite_area Δ hf F hs hd z hz)

end WP.Geometry.HyperbolicModel.FiniteCut

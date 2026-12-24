import Papers.WP.Proof.Geometry.ConvexDomainPrimitiveClasses
import Papers.WP.Proof.Geometry.HyperbolicLocalShortSpectrum

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology MeasureTheory

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
variable (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hne : C.Nonempty)
variable (hQ : IsCompact (imageDomain Γ C))

include hQ in
/-- Compactness of this actual image suffices, even when the whole ambient area is infinite. -/
lemma area_finite_of_compact_image : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤ :=
  hQ.measure_lt_top.ne

/-- This is the old concrete local catalog, with exactly the actual image Q as its compact set. -/
def compactShortClasses (L : ℝ) : Finset (Classes.Primitive Γ) :=
  FreeLoops.localShortClasses Γ (imageDomain Γ C) hQ L

lemma mem_compactShortClasses (L : ℝ) (c : Classes.Primitive Γ) :
    c ∈ compactShortClasses Γ C hQ L ↔
      (representative Γ C hInv hc hconv hne c).period ≤ L := by
  change c ∈ FreeLoops.localShortClasses Γ (imageDomain Γ C) hQ L ↔ Classes.length Γ c ≤ L
  rw [FreeLoops.mem_localShortClasses]
  constructor
  · exact And.left
  · intro hL
    have hx : OrbitSurface.projection Γ ((Classes.representative Γ c).axis 0) ∈ Classes.trace Γ c :=
      ⟨_, mem_range_self 0, rfl⟩
    exact ⟨hL, _, hx, ambient_trace_subset Γ C hInv hc hconv hne c hx⟩

lemma compactShortClasses_empty_of_subsingleton [Subsingleton Γ] (L : ℝ) :
    compactShortClasses Γ C hQ L = ∅ := by
  let := classes_isEmpty_of_subsingleton Γ
  exact Finset.eq_empty_of_isEmpty _

end WP.Geometry.HyperbolicModel.ConvexDomain

import Papers.WP.Proof.Topology.ActualFiniteCutOriginalCellularEuler
import Papers.WP.Proof.Topology.CoreGenerator.Algebra

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreGenerator
open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut FiniteCut.OriginalBD FiniteCut.CWCount WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "B" => borderedGeometry Δ F z hz hf hs hd

/-- The SAME actual finite-cut core's genuine three-term singular Euler
identity implies this bound without a surface-presentation premise. -/
theorem native_negativeEuler_le_firstBetti :
    (B).negativeEuler ≤ Module.finrank ℚ (RationalHomology.group (B).surface.Point 1) := by
  have he := oldChi_eq_negativeEuler Δ F z hz hf hs hd
  have hb := oldChi_eq_rawBetti Δ F z hz hf hs hd
  rw [he] at hb
  change -((B).negativeEuler : ℤ) =
    (Module.finrank ℚ (RationalHomology.group (B).surface.Point 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group (B).surface.Point 1) +
      Module.finrank ℚ (RationalHomology.group (B).surface.Point 2) at hb
  omega

/-- Exact algebraic consequence of an actual rational Hurewicz spanning map.
That generic degree-one topology input is explicit here, not yet asserted. -/
theorem native_generator_bound_of_loop_span (x : (B).surface.Point)
    (h : FundamentalGroup (B).surface.Point x →*
      Multiplicative (RationalHomology.group (B).surface.Point 1))
    (hh : Submodule.span ℚ (range (fun g => (h g).toAdd)) = ⊤)
    (s : Finset (FundamentalGroup (B).surface.Point x))
    (hsgen : Subgroup.closure (s : Set (FundamentalGroup (B).surface.Point x)) = ⊤) :
    (B).negativeEuler ≤ s.card :=
  (native_negativeEuler_le_firstBetti Δ F z hz hf hs hd).trans
    (finrank_le_generator_card h hh s hsgen)

end WP.V5.Stage1.CoreGenerator

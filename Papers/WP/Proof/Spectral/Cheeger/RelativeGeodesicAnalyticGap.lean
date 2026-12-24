import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNeumannGap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothToWeak

/-! The analytic Neumann inequality on the actual original cut. The
remaining input is the relative isoperimetric lower bound for its own
area and perimeter. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic WP.Analysis.RelaxedCheeger

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "μ" => canonicalArea Γ C

include hf hs hd

/-- The real weak test obligation in (Q.5) is a consequence of the genuine
relative isoperimetric bound on the original cut. -/
theorem finiteCut_compactRealWeakVariance_of_relative_perimeter {h : ℝ≥0∞}
    (hh : h ≠ ⊤)
    (hcut : ∀ D : Set (Space Γ C), ∀ hm : MeasurableSet D, ∀ hn : μ D ≠ ⊤,
      μ D ≤ μ univ / 2 → h * μ D ≤ perimeter μ D hm hn) :
    CompactRealWeakVarianceBound Γ C hI (h ^ (2 : ℕ) / 4) := by
  intro f _ hL2 gx gy hW hFinite
  exact finiteCut_real_weak_cheeger_of_relative_perimeter Δ hf F hs hd z hz
    hh hcut f hL2 _ _ hW (lt_top_iff_ne_top.mpr hFinite)

/-- The analytic part of M.1 in the original complete Neumann form, at the
paper's coefficient h²/4, for the very same finite-cut quotient. -/
theorem finiteCut_neumann_cheeger_of_relative_perimeter {h : ℝ≥0∞}
    (hh : h ≠ ⊤)
    (hcut : ∀ D : Set (Space Γ C), ∀ hm : MeasurableSet D, ∀ hn : μ D ≠ ⊤,
      μ D ≤ μ univ / 2 → h * μ D ≤ perimeter μ D hm hn) :
    originalNeumannVarianceGap Γ C hI (h ^ (2 : ℕ) / 4).toReal := by
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
  apply original_finiteCut_neumann_variance_gap_of_compact_weak Δ hf F hs hd z hz
  intro f hsupp hL2 gx gy hw hfin
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.pow_ne_top hh) (by norm_num))]
  exact compact_weak_variance_bound_of_real_parts Γ C hI
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (h ^ (2 : ℕ) / 4)
    (finiteCut_compactRealWeakVariance_of_relative_perimeter Δ hf F hs hd z hz hh hcut)
    f hsupp hL2 gx gy hw hfin

end WP.V5.EndpointCuts

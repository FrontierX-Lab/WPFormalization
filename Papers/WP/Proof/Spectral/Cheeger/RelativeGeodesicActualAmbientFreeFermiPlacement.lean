import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalEffectiveDeck
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiBandPlacement

/-! Exact placement on the original free matrix quotient. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar WP.Topology.SimpleLoopPrimitive
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Place the whole original regular Fermi contour at the prescribed
physical parallel. Intersections with a chosen regular auxiliary rail
are removed by the actual finite ambient motion. The exact original
lift parameter and all protected companions persist throughout. -/
theorem exists_actual_free_matrix_fermi_parallel_placement_in_protected_band {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (hExclude : ∀ i (c : Γ), ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ)))
    (ρ lo hi R : ℝ) (hLo : -ρ < lo) (hHi : hi < ρ) (hR : R ∈ Ioo lo hi)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    let P := conjugator γ hγ
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ r ∈ Ioo lo hi, ∀ s : ℝ, π (P • fermiPoint r s) ∈
      interior (imageDomain Γ C) \ ⋃ i, (fixed i).trace) →
    ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  obtain ⟨X,l,hl,_⟩ := exists_surface_group_with_original_free_matrix_deck Δ
  exact exists_actual_original_fermi_parallel_placement_in_protected_band Δ F z hz X l (le_of_eq hl.symm)
    γ hγ q hq hReg hSimple hDeck hInterior fixed hNonNull δ Lδ hLiftδ hEndδ hExclude ρ lo hi R hLo hHi hR hρ

end WP.Spectral.RelativeGeodesic

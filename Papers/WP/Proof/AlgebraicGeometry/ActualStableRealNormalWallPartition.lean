import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShadow

/-! The actual normal shadows are pairwise disjoint open sets of physical boundary length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar

variable {U : Set ℍ} (o : ℍ) (ho : o ∈ interior U) (i j : BoundaryWall U)

def shadow : Set ℝ := {s | polynomial
  ((wallFrame U o ho j)⁻¹ * wallFrame U o ho i) (Real.exp s) < 0}

theorem shadow_open : IsOpen (shadow o ho i j) :=
  isOpen_lt (by unfold polynomial; fun_prop) continuous_const

theorem shadow_end {s : ℝ} (hs : s ∈ shadow o ho i j) :
    ∀ᶠ t in atTop, wallFrame U o ho i • fermiPoint t s ∈ wallOutside U o ho j := by
  have h := reaches ((wallFrame U o ho j)⁻¹ * wallFrame U o ho i) s hs
  simp only [mul_smul] at h
  exact h

theorem shadow_mem (hc : IsClosed U) (hv : GeodesicallyConvex U)
    {t s : ℝ} (ht : 0 < t)
    (h : wallFrame U o ho i • fermiPoint t s ∈ wallOutside U o ho j) :
    s ∈ shadow o ho i j := by
  have h₀ : wallFrame U o ho i • fermiPoint 0 s ∈ U := by
    apply hc.frontier_subset
    apply i.property.choose_spec.2
    rw [← (wallFrame_spec U o ho i).1]
    exact ⟨s, by
      unfold conjugateAxis
      congr 1
      apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint, axis]⟩
  apply enters _ s t ht
  · rw [mul_smul]
    exact wall_inside_nonneg U hv o ho j _ h₀
  · rw [mul_smul]
    exact h

theorem shadow_disjoint (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) :
    Pairwise (fun j k => Disjoint (shadow o ho i j) (shadow o ho i k)) := by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro s hj hk
  obtain ⟨t, ht, ht'⟩ := ((shadow_end o ho i j hj).and (shadow_end o ho i k hk)).exists
  exact Set.disjoint_left.mp (wallOutside_pairwise_disjoint U hc hv hb o ho hjk) ht ht'

theorem shadows (hc : IsClosed U) (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {s : ℝ} (hs : ∀ᶠ t in atTop, wallFrame U o ho i • fermiPoint t s ∉ U) :
    s ∈ ⋃ j, shadow o ho i j := by
  obtain ⟨t, ht, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and hs).exists
  obtain ⟨j, hj⟩ := outside_covered_by_walls U hc hb o ho _ he
  exact mem_iUnion.mpr ⟨j, shadow_mem o ho i j hc hv ht hj⟩

include o ho in
theorem countable_walls (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) : Countable (BoundaryWall U) := by
  apply (wallOutside_pairwise_disjoint U hc hv hb o ho).countable_of_isOpen_disjoint
  · exact fun k => isOpen_lt (by fun_prop) continuous_const
  · intro k
    refine ⟨wallFrame U o ho k • verticalPoint (-1) 1 one_pos, ?_⟩
    change ((wallFrame U o ho k)⁻¹ •
      (wallFrame U o ho k • verticalPoint (-1) 1 one_pos)).re < 0
    rw [inv_smul_smul]
    norm_num [verticalPoint, UpperHalfPlane.re]

end WP.Geometry.HyperbolicGaps.Normal

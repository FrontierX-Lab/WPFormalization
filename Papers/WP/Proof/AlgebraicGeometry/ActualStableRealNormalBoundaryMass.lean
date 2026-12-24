import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallPartition

/-! For each original positive marked cuff the sum of the shadow widths equals its length. -/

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

open scoped ENNReal

def cuffWall (i : Fin n) (hi : 0 < L i) : BoundaryWall C :=
  ⟨axisSet (ρ.val.hom (P.generator i)), by
    obtain ⟨a, ha, b, hb, htr⟩ := ρ.property.boundary_axial i hi
    obtain ⟨F, hF, _⟩ := actual_axis_frame _ a ha b hb htr
    refine ⟨F, ?_, ρ.property.boundary_frontier i hi⟩
    rw [axisSet_eq_range _ a ha b hb htr, show a = conjugateAxis F from funext hF]⟩

theorem actual_boundary : LocallyGeodesicBoundary C :=
  (actual_marked_reference_cuff_frontier_of_lift P L ρ
    (classicalLift (Deck Γ) (Γ).property.2)).1

theorem actual_shadows (hL : ∀ i, 0 < L i) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) : ∀ᵐ s : ℝ, ∃! j, s ∈ shadow o ho i j := by
  have hv := coreDomain_convex (Deck Γ)
  have hc := coreDomain_closed (Deck Γ)
  have hb := actual_boundary ρ
  filter_upwards [actual_exit ρ hL _ (wall_inside_nonneg _ hv o ho i)] with s hs
  obtain ⟨j, hj⟩ := mem_iUnion.mp (shadows o ho i hc hv hb hs)
  exact ⟨j, hj, fun k hk => (shadow_disjoint o ho i hc hv hb).eq
    (not_disjoint_iff.mpr ⟨s, hk, hj⟩)⟩

theorem actual_mass (hL : ∀ i, 0 < L i) (o : ℍ) (ho : o ∈ interior C)
    (i : Fin n) (b : ℝ) :
    (∑' j, volume (Ico b (b + L i) ∩ shadow o ho (cuffWall ρ i (hL i)) j)) =
      ENNReal.ofReal (L i) := by
  let W := cuffWall ρ i (hL i)
  let I := Ico b (b + L i)
  have hv := coreDomain_convex (Deck Γ)
  have hc := coreDomain_closed (Deck Γ)
  have hb := actual_boundary ρ
  let _ : Countable (BoundaryWall C) := countable_walls o ho hc hv hb
  have he : (⋃ j, I ∩ shadow o ho W j) =ᵐ[volume] I := by
    filter_upwards [actual_shadows ρ hL o ho W] with s hs
    apply propext
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.1,
      fun h => mem_iUnion.mpr ⟨hs.choose, h, hs.choose_spec.1⟩⟩
  rw [← measure_iUnion (f := fun j => I ∩ shadow o ho W j)
    (fun j k h => (shadow_disjoint o ho W hc hv hb h).mono inter_subset_right inter_subset_right)
    (fun j => measurableSet_Ico.inter (shadow_open o ho W j).measurableSet), measure_congr he]
  unfold I
  rw [Real.volume_Ico, add_sub_cancel_left]

end WP.Geometry.HyperbolicGaps.Normal

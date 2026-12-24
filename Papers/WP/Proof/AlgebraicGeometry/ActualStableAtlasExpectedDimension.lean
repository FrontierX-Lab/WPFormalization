import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMonogenicModel
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilParameterDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableKnownDimensionPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAtlasDimensionDifference

/-! Dimension of the moduli stack of stable pointed curves at every stable index. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

open PencilSlice NodalFreshMark


/-- On a nonempty chart, the number of free parameters in the pencil
minus those of a pencil on the fixed curve is exactly the moduli dimension. -/
theorem fixed_dimension (hr : 2 < 2 * g + n) {d : ℕ} [SmoothOfRelativeDimension d q]
    (hn : Normalized q G) (z : T) : d = WP.dimension g n := by
  have : Smooth q := SmoothOfRelativeDimension.smooth d q
  have : JacobsonSpace ↥T := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set T).Nonempty from ⟨z, trivial⟩) isClosed_univ.isLocallyClosed
  let x := pointOfClosedPoint q y hy
  have hx : x ≫ q = 𝟙 _ := pointOfClosedPoint_comp q y hy
  let D := cartesianStableFamily G x
  obtain ⟨m, u, w, hu, ⟨a⟩, hw, hP, hR⟩ := PencilGrad.monogenic_model hr D
  have he := comparison_difference (d := d) hr m hn x hx u hu a w hw
    (PencilLift.Comparison.comparison_dimension hr m D)
  rw [PencilTangent.parameter_dimension w hP hR] at he
  unfold WP.dimension
  omega

/-- Every smooth normalized chart has constant dimension 3g + n − 3,
including at nodal curves. -/
theorem expected (hr : 2 < 2 * g + n) : Expected g n := by
  intro S p _ F hn
  classical
  choose U d hx hU using actualSmooth_exists_fixedRelativeDimensionNeighbourhood p
  have hc : ⨆ x, U x = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top U (P := @SmoothOfRelativeDimension
    (WP.dimension g n)) hc).mpr
  intro x
  have := hU x
  have he := fixed_dimension (d := d x) hr (normalized_restrict hn hr (U x).ι) ⟨x, hx x⟩
  exact he ▸ hU x

/-- Actual complex étale presentation with precisely the expected dimension
and with analytic frames of the marked cotangent lines. -/
def presentation (hr : 2 < 2 * g + n) : ComplexEtale.Presentation g n :=
  Expected.presentation (expected hr) hr


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

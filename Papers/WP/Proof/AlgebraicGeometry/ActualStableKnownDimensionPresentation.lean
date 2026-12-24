import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSmoothAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStableMarkedPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasLowGenusDimension

/-! Relative dimension on actual étale charts. -/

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

/-- Dimension calculation for individual smooth étale charts.
The comparison condition is tested only against locally finite type schemes. -/
def Expected (g n : ℕ) : Prop :=
  ∀ {S : Scheme.{0}} (p : S ⟶ K) [Smooth p] (F : StableMarkedCurveFamily S g n),
    Normalized p F → SmoothOfRelativeDimension (WP.dimension g n) p

theorem Expected.trinion : Expected 0 3 :=
  fun _ _ D h => trinion_dimension D h

theorem Expected.elliptic : Expected 1 1 :=
  fun _ _ D h => elliptic_dimension D h

theorem Expected.four : Expected 0 4 :=
  fun _ _ D h => four_dimension D h

theorem Expected.chart (h : Expected g n) (hr : 2 < 2 * g + n)
    {ι : Type} {Y : ι → Model g n} [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (ha : chartAtlas Y) (i : ι) : SmoothOfRelativeDimension (WP.dimension g n) (Y i).ground := by
  have := smooth_of_chartAtlas hr ha i
  exact h _ _ (normalized_atlas ha i)

theorem Expected.atlas (h : Expected g n) (hr : 2 < 2 * g + n) :
    ∃ (ι : Type) (Y : ι → Model g n),
      (∀ i, SmoothOfRelativeDimension (WP.dimension g n) (Y i).ground) ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n), AtlasAt Y q D := by
  obtain ⟨_, _, ι, Y, hs, ha⟩ := smooth_stable_marked_deligne_mumford g n hr
  have H : chartAtlas Y := fun X => ha X.ground X.family
  exact ⟨ι, Y, fun i => by
    have := hs i
    exact h _ _ (normalized_atlas H i), ha⟩

/-- An actual complex presentation, including simultaneous frames for all
marked cotangent lines and the analytic coordinate transitions. -/
def Expected.presentation (h : Expected g n) (hr : 2 < 2 * g + n) :
    ComplexEtale.Presentation g n := by
  let ι := (h.atlas hr).choose
  let Y := (h.atlas hr).choose_spec.choose
  have hd : ∀ i, SmoothOfRelativeDimension (WP.dimension g n) (Y i).ground :=
    (h.atlas hr).choose_spec.choose_spec.1
  have ha : chartAtlas Y := fun X => (h.atlas hr).choose_spec.choose_spec.2 X.ground X.family
  exact ComplexEtale.presentation ha hr

def trinion_presentation : ComplexEtale.Presentation 0 3 :=
  Expected.trinion.presentation (by decide)

def elliptic_presentation : ComplexEtale.Presentation 1 1 :=
  Expected.elliptic.presentation (by decide)

def four_presentation : ComplexEtale.Presentation 0 4 :=
  Expected.four.presentation (by decide)

/-- A dimension computation for one actual atlas transfers to all
normalized charts, since one comparison meets each nonempty open. -/
theorem expected_of_atlas (hr : 2 < 2 * g + n)
    {ι : Type} {Y : ι → Model g n} (h : chartAtlas Y)
    (hd : ∀ i, SmoothOfRelativeDimension (WP.dimension g n) (Y i).ground) : Expected g n := by
  intro S p _ F hn
  apply dimension_of_witness hr hn
  intro U hU
  obtain ⟨P, C, hc, he, hs⟩ := h (pointed (U.ι ≫ p) (cartesianStableFamily F U.ι))
  obtain ⟨i, z, _⟩ := hs (Classical.choice hU)
  exact ⟨_, _, _, P i, C i, hd i, hc i, he i, ⟨z⟩⟩


end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

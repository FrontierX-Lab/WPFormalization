import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasExpectedDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableKnownDimensionPsi

/-! Real cohomology and marked classes on a single countable stable atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

def Charts (hr : 2 < 2 * g + n) := (PencilSlice.countable_atlas hr).choose

def families (hr : 2 < 2 * g + n) : Charts hr → Family g n :=
  (PencilSlice.countable_atlas hr).choose_spec.choose

instance countable : Countable (Charts hr) :=
  (PencilSlice.countable_atlas hr).choose_spec.choose_spec.1

instance affine (i : Charts hr) : IsAffine (families hr i).base :=
  (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.1 i

theorem covers {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n) :
    AtlasAt (families hr) q D :=
  (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.2.2 q D

theorem atlas : chartAtlas (families hr) := fun X => covers hr X.ground X.family

instance dimension_at (i : Charts hr) :
    SmoothOfRelativeDimension (WP.dimension g n) (families hr i).ground := by
  have hs : ∀ i, Smooth (families hr i).ground :=
    (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.2.1
  exact AtlasDimension.Expected.chart (AtlasDimension.expected hr) hr (atlas hr) i

def charts (hr : 2 < 2 * g + n) : Presentation g n :=
  presentation (atlas hr) hr

theorem connections : Nonempty (charts hr).Connections := presentation_connections (atlas hr) hr

def psi (hr : 2 < 2 * g + n) : Fin n → (charts hr).C.evenClass 1 :=
  markedPsi (atlas hr) hr

theorem psi_eq (T : ∀ k, (charts hr).X.Frames k)
    (D : ∀ k, OpenComplexLineConnection (charts hr).C
      ((charts hr).X.line k (T k))) : psi hr = (charts hr).X.realPsi T D :=
  markedPsi_eq (atlas hr) hr T D

theorem above_dimension (k : ℕ) (hk : 2 * WP.dimension g n < k) :
    IsZero ((charts hr).realCohomology k) :=
  (charts hr).above_dimension k hk

end WP.AlgebraicGeometry.MarkedCurves.StableReal

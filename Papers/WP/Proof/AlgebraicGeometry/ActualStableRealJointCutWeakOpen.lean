import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakOff

/-! Exact perturbations supported on an invariant smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {I J : Type} {N : ℕ}

def CompatibleOn (C : OpenSmoothChartArrows I J E) (M : I → Set E)
    (a : I → E → Alt d k) : Prop :=
  ∀ e x, x ∈ C.overlap e → x ∈ M (C.source e) → a (C.source e) x =
    (a (C.target e) (C.arrow e x)).compContinuousLinearMap (fderiv ℝ (C.arrow e) x)

theorem mass_open (C : OpenSmoothChartArrows I J E) (U : TracePartition C N)
    (hu : U.Exchange U) (M : I → Set E)
    (he : ∀ e x, x ∈ C.overlap e → (x ∈ M (C.source e) ↔ C.arrow e x ∈ M (C.target e)))
    (Q : I → E → Alt d 2) (η : I → E → Alt d 1) (A : I → E → Alt d 2)
    (hq : ∀ i, ∀ x ∈ M i, Differentials (Q i) 0 x)
    (ha : ∀ i, ∀ x ∈ M i, Differentials (η i) (A i) x)
    (hz : ∀ i, ∀ x ∈ C.chart i, x ∉ M i → ∀ᶠ y in 𝓝 x, η i y = 0 ∧ A i y = 0)
    (hQ : CompatibleOn C M Q) (hη : CompatibleOn C M η) (hA : CompatibleOn C M A)
    (hi : ∀ k, Integrable (fun x => U.weight k x * liouville (Q (U.chart k) x))) :
    (∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x + A (U.chart k) x)) =
       ∑ k, ∫ x, U.weight k x * liouville (Q (U.chart k) x) := by
  refine mass_off C U hu Q η A ?_ ?_ hi
  · intro i x hx
    by_cases hs : x ∈ M i
    · exact Or.inl ⟨hq i x hs, ha i x hs⟩
    exact Or.inr (hz i x hx hs)
  intro e x hx
  by_cases hs : x ∈ M (C.source e)
  · exact Or.inr ⟨hQ e x hx hs, hη e x hx hs, hA e x hx hs⟩
  exact Or.inl ⟨(hz _ _ (C.overlapSub e hx) hs).self_of_nhds.1,
    (hz _ _ (C.mapsTo e hx) (mt (he e x hx).mpr hs)).self_of_nhds.1⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

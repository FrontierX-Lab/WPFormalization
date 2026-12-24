import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSlowControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPoincareComparison

/-! An analytic crossing chart on every framed piece of the actual stable atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces StableMarkedFamilyOver
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

def joined (i : Idx) : Option (Charts hr) → Family g n
  | none => (domains hr).family i
  | some j => families hr j

theorem joined_atlas (i : Idx) {T : Scheme.{0}} (q : T ⟶ Spec (CommRingCat.of ℂ))
    (D : StableMarkedCurveFamily T g n) : AtlasAt (joined hr i) q D := by
  obtain ⟨P,C,hu,he,hc⟩ := covers hr q D
  let j := (domains hr i).j
  let _ := (domains hr i).immersion
  let Q : Option (Charts hr) → Scheme.{0} :=
    fun a => Option.elim a (pullback (C i.1).right j) P
  let R : ∀ a, MarkedChartSpan q (joined hr i a).ground D (joined hr i a).family (Q a) :=
    fun a => Option.casesOn a ((C i.1).restrictRight j) C
  refine ⟨Q,R,?_,?_,?_⟩
  · rintro (_|a)
    · exact (C i.1).restrictRight_universal j (hu i.1)
    exact hu a
  · rintro (_|a)
    · exact (C i.1).restrictRight_etale j
    exact he a
  intro x
  obtain ⟨a,z,hz⟩ := hc x
  exact ⟨some a,z,hz⟩

structure Coordinates (U : Set E) (p : E) where
  axes : Finset (Fin d)
  coord : E → Model d
  center : coord p = 0
  smooth : ContDiffAt ℝ ω coord p
  linear : E ≃L[ℝ] Model d
  derivative : HasFDerivAt coord linear.toContinuousLinearMap p
  exact_locus : ∀ᶠ y in 𝓝 p, y ∈ U ↔ ∀ j ∈ axes, coord y j ≠ 0

theorem adapted (i : Idx) (p : V) (hp : p ∈ (charts hr).C.chart i) :
    Nonempty (Coordinates (smoothOpen hr i) p) := by
  classical
  let A := (domains hr i).coordinates
  let Y := joined hr i
  let _ : IsAffine (Y none).base := (domains hr i).affine
  let _ := (domains hr i).immersion
  let _ : Smooth (families hr i.1).ground := SmoothOfRelativeDimension.smooth d₀ _
  let _ : LocallyOfFiniteType (Y none).ground :=
    inferInstanceAs (LocallyOfFiniteType ((domains hr i).j ≫ (families hr i.1).ground))
  let x := complexify d₀ p
  have hx : x ∈ A.domain := hp
  obtain ⟨P,hP⟩ := Smoothing.exact_parameters Y none A hx
    (joined_atlas hr i Forget.Fibre.Jet.base)
  let _ := Smoothing.finite_nodes (Y none).family (A.point x)
  obtain ⟨e,c,ha,he,h₀,L,hL⟩ := P.coordinates
  let s := (Set.finite_range e).toFinset
  refine ⟨s,c ∘ complexify d₀,h₀,
    (ha.contDiffAt.restrict_scalars ℝ).comp p (complexify d₀).contDiff.contDiffAt,
    (complexify d₀).trans (L.restrictScalars ℝ),
    (hL.restrictScalars ℝ).comp p (complexify d₀).hasFDerivAt,?_⟩
  filter_upwards [((complexify d₀).continuousAt.eventually hP),
    ((complexify d₀).continuousAt.eventually (A.isOpen.eventually_mem hx))]
    with y h hy
  constructor
  · intro h' j hj
    obtain ⟨l,rfl⟩ := (Set.Finite.mem_toFinset _).mp hj
    rw [Function.comp_apply,he]
    exact h.mp h'.2 l
  · intro H
    refine ⟨hy,h.mpr (fun j => ?_)⟩
    rw [← he]
    exact H _ ((Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩)

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

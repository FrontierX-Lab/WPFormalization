import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleParameterIntegral

/-! A holomorphic primitive on the first factor, with holomorphic dependence on the second. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U W : Set E} {Ω : E × E → E →L[ℂ] ℂ} {a y z : E}

def stripForm (a : E) (Ω : E × E → E →L[ℂ] ℂ) (p : (E × E) × ℂ) :=
  Ω (a + p.2 • (p.1.1 - a),p.1.2) (p.1.1 - a)

def radialAction (a : E) (Ω : E × E → E →L[ℂ] ℂ) := inTime (stripForm a Ω)

theorem strip_smooth (hu : Convex ℝ U) (ha : a ∈ U)
    (h : ∀ p ∈ U ×ˢ W, ContDiffAt ℂ ∞ Ω p) : OnTimes (stripForm a Ω) (U ×ˢ W) := by
  intro p hp t ht
  have hm : (a + (t:ℂ) • (p.1 - a),p.2) ∈ U ×ˢ W := by
    rw [Complex.coe_smul]
    exact ⟨hu.add_smul_sub_mem ha hp.1 (by rwa [uIcc_of_le zero_le_one] at ht),hp.2⟩
  let f := fun q : (E × E) × ℂ => (a + q.2 • (q.1.1 - a),q.1.2)
  have hf : ContDiffAt ℂ ∞ f (p,(t:ℂ)) := by unfold f; fun_prop
  exact ((h _ hm).comp (p,(t:ℂ)) hf).clm_apply
    (show ContDiffAt ℂ ∞ (fun q : (E × E) × ℂ => q.1.1 - a) (p,(t:ℂ)) by fun_prop)

theorem action_difference_integral (hu : Convex ℝ U) (ha : a ∈ U) (hz : z ∈ U) (hy : y ∈ W)
    (h : ∀ p ∈ U ×ˢ W, ContDiffAt ℂ ∞ Ω p) {B : E → ℂ}
    (hb : ∀ x ∈ U, HasFDerivAt B (Ω (x, y)) x) :
    radialAction a Ω (z,y) = B z - B a := by
  let r := ray a (z - a)
  have hr (t : ℝ) (ht : t ∈ uIcc 0 1) : r t ∈ U :=
    hu.add_smul_sub_mem ha hz (by rwa [uIcc_of_le zero_le_one] at ht)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (B ∘ r) (stripForm a Ω ((z,y),(t:ℂ))) t := by
    simp only [stripForm,Complex.coe_smul]
    exact ((hb _ (hr t ht)).restrictScalars ℝ).comp_hasDerivAt t (ray_derivative a (z-a) t)
  have hc := family_continuous (strip_smooth hu ha h) (p := (z,y)) ⟨hz,hy⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have h₁ : r 1 = z := by simp [r,ray]
  have h₀ : r 0 = a := ray_zero _ _
  rw [Function.comp_apply,Function.comp_apply,h₁,h₀] at hh
  exact hh

def ClosedSlices (Ω : E × E → E →L[ℂ] ℂ) (U W : Set E) : Prop :=
  ∀ y ∈ W, ∀ z ∈ U, ∀ u v,
    fderiv ℂ (fun q => Ω (q,y)) z u v = fderiv ℂ (fun q => Ω (q,y)) z v u

theorem radial_derivative (hu : Convex ℝ U) (ho : IsOpen U) (ha : a ∈ U) (hz : z ∈ U)
    (hy : y ∈ W) (h : ∀ p ∈ U ×ˢ W, ContDiffAt ℂ ∞ Ω p) (hc : ClosedSlices Ω U W) :
    HasFDerivAt (fun p => radialAction a Ω (p,y)) (Ω (z,y)) z := by
  let f := fun p => Ω (p,y)
  have hd (p) (hp : p ∈ U) : DifferentiableAt ℂ f p :=
    ((h (p,y) ⟨hp,hy⟩).differentiableAt (by simp)).comp p
      (hasFDerivAt_prodMk_left p y).differentiableAt
  have he (p) (hp : p ∈ U) : fderiv ℝ f p = (fderiv ℂ f p).restrictScalars ℝ :=
    ((hd p hp).hasFDerivAt.restrictScalars ℝ).fderiv
  obtain ⟨B,hB⟩ := hu.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    («ω» := f) (fun p hp => ((hd p hp).restrictScalars ℝ).differentiableWithinAt)
    (fun p hp u v => by rw [he p hp]; exact hc y hy p hp u v)
  apply ((hB z hz).sub_const (B a)).congr_of_eventuallyEq
  filter_upwards [ho.eventually_mem hz] with q hq
  exact action_difference_integral hu ha hq hy h hB

variable [LocallyCompactSpace E]

theorem radial_smooth (hu : Convex ℝ U) (ho : IsOpen U) (hw : IsOpen W) (ha : a ∈ U)
    (hz : z ∈ U) (hy : y ∈ W) (h : ∀ p ∈ U ×ˢ W, ContDiffAt ℂ ∞ Ω p) :
    ContDiffAt ℂ ∞ (radialAction a Ω) (z,y) :=
  (inTime_smooth (ho.prod hw) (strip_smooth hu ha h)).contDiffAt
    ((ho.prod hw).mem_nhds ⟨hz,hy⟩)

theorem radial_first (hu : Convex ℝ U) (ho : IsOpen U) (hw : IsOpen W) (ha : a ∈ U)
    (hz : z ∈ U) (hy : y ∈ W) (h : ∀ p ∈ U ×ˢ W, ContDiffAt ℂ ∞ Ω p)
    (hc : ClosedSlices Ω U W) (v : E) :
    fderiv ℂ (radialAction a Ω) (z,y) (v,0) = Ω (z,y) v := by
  have hd := (radial_smooth hu ho hw ha hz hy h).differentiableAt (by simp)
  have ht := hd.hasFDerivAt.comp z (f := fun q => (q,y)) (hasFDerivAt_prodMk_left z y)
  exact congrArg (fun L : E →L[ℂ] ℂ => L v) (ht.unique (radial_derivative hu ho ha hz hy h hc))


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

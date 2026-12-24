import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilySliceLimit

/-! Extend a compactly supported weight by zero beyond a moving coordinate chart. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

namespace FamilySlice

variable {y : Model d} (D E : FamilySlice P j y)

open Classical in
def visible (w : ℂ → ℝ) (p : Point (X)) : ℝ :=
  if ∃ z ∈ ball (0 : ℂ) D.radius, p = D.point z then w (D.inv p).2 else 0

theorem visible_at (w : ℂ → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.radius) :
    D.visible w (D.point z) = w z := by
  have h : D.inv (D.point z) = (y, z) := (D.germ z hz).2.1.eq_of_nhds
  rw [visible,ite_eq_left ⟨z,hz,rfl⟩,h]

theorem visible_in {w : ℂ → ℝ} {p : Point (X)} (h : D.visible w p ≠ 0) :
    ∃ z ∈ ball (0 : ℂ) D.radius, p = D.point z ∧ w z ≠ 0 := by
  by_cases ht : ∃ z ∈ ball (0 : ℂ) D.radius, p = D.point z
  · obtain ⟨z,hz,rfl⟩ := ht
    exact ⟨z,hz,rfl,(D.visible_at w hz) ▸ h⟩
  exact (h (ite_eq_right ht)).elim

theorem visible_zero {w : ℂ → ℝ} (hw : HasCompactSupport w)
    (hi : tsupport w ⊆ ball (0 : ℂ) E.radius)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.radius) (hn : z ∉ D.overlap E) :
    E.visible w ∘ D.point =ᶠ[𝓝 z] 0 := by
  classical
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hb
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb)
  let f := fun t => (E.inv (D.point t)).2
  have hf : ∀ᶠ t in (l : Filter ℂ), f t ∈ tsupport w ∧ D.point t = E.point (f t) := by
    filter_upwards [hh] with t ht
    obtain ⟨a,ha,he,hp⟩ := E.visible_in (w := w) (p := D.point t) ht
    rw [show f t = a from D.transfer_eq E ha he]
    exact ⟨subset_tsupport _ hp,he⟩
  obtain ⟨t,ht,he⟩ := ultralimit_of_mem (f := f) hw (hf.mono fun _ h => h.1)
  have hid : Tendsto id l (𝓝 z) := tendsto_id.mono_left hl
  exact hn ⟨hz,t,hi ht,D.same_limit E hz (hi ht) hid he (hf.mono fun _ h => h.2)⟩

end FamilySlice

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

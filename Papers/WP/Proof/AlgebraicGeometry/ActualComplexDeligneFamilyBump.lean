import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGermSameLimit

/-! Extending a compactly supported function by zero through a total-space chart. -/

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

structure FamilyBump (P : Pieces Y d) (j : Index Y) where
  chart : Model d × ℂ → Point (P.family j).family.prestable.curve
  read : Point (P.family j).family.prestable.curve → Model d × ℂ
  val : Model d × ℂ → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val
  germ : ∀ q ∈ tsupport val, FamilyGerm (P := P) (j := j) chart read q

namespace FamilyBump

variable (B : FamilyBump P j)
    {H : Model d × ℂ → Point (P.family j).family.prestable.curve}
    {r : Point (P.family j).family.prestable.curve → Model d × ℂ}
    {q : Model d × ℂ}

open Classical in
def ext (t : Place) : ℝ := if B.chart (B.read t) = t then B.val (B.read t) else 0

theorem ext_at {z : Total} (hz : z ∈ tsupport B.val) :
    B.ext (B.chart z) = B.val z := by
  have hr : B.read (B.chart z) = z := (B.germ z hz).2.1.eq_of_nhds
  rw [ext, hr, ite_eq_left rfl]

theorem ext_in {p : Place} (h : B.ext p ≠ 0) :
    B.chart (B.read p) = p ∧ B.val (B.read p) ≠ 0 := by
  by_cases he : B.chart (B.read p) = p
  · rw [ext, ite_eq_left he] at h
    exact ⟨he, h⟩
  exact (h (ite_eq_right he)).elim

theorem ext_zero (h : FamilyGerm (P := P) (j := j) H r q)
    (hn : ¬ ∃ z ∈ tsupport B.val, H q = B.chart z) :
    B.ext ∘ H =ᶠ[𝓝 q] 0 := by
  classical
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hb
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb)
  let f := B.read ∘ H
  have hf : ∀ᶠ t in (l : Filter (Total)), f t ∈ tsupport B.val ∧ H t = B.chart (f t) := by
    filter_upwards [hh] with t ht
    obtain ⟨he, hp⟩ := B.ext_in (p := H t) ht
    exact ⟨subset_tsupport _ hp, he.symm⟩
  obtain ⟨t, ht, he⟩ := ultralimit_of_mem (f := f) B.compact (hf.mono fun _ h' => h'.1)
  have hid : Tendsto id l (𝓝 q) := tendsto_id.mono_left hl
  exact hn ⟨t, ht, h.same_limit (B.germ t ht) hid he (hf.mono fun _ h' => h'.2)⟩

theorem ext_smooth (h : FamilyGerm (P := P) (j := j) H r q) :
    ContDiffAt ℝ ∞ (B.ext ∘ H) q := by
  by_cases hn : ∃ z ∈ tsupport B.val, H q = B.chart z
  · obtain ⟨z, hz, he⟩ := hn
    obtain ⟨ha, _, ht⟩ := h.transition (B.germ z hz) he
    apply (B.smooth.contDiffAt.comp q (ha.restrictScalars (𝕜 := ℝ)).contDiffAt
      ).congr_of_eventuallyEq
    filter_upwards [ht] with w hw
    exact ite_eq_left hw.1
  exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (B.ext_zero h hn)

end FamilyBump
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFactor

/-! Fixed affine reading on a three-point sphere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback


variable (C : StableMarkedCurveFamily k 0 3) (A : Family 0 (n + 1))
    [IsAffine A.base] [IsReduced A.base] (x : Point A.base)

open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback
open Fibre.MarkDisk StableReal.Joint StableReal.Joint.Surface
open Deligne Deligne.Sections Deligne.Retained Deligne.Retained.Valuation

variable (X : StableMarkedCurveFamily k g (n + 1)) (Z : AtMark X)
    (u : X.prestable.curve ⟶ C.prestable.curve)
    (h : X.prestable.marks 0 ≫ u = 𝟙 k ≫ C.prestable.marks 0)
    (a : Retained.Chart C 0) (b : Retained.Chart X 0)
    (s : unit k ≅ markedCotangent C 0) (r : unit k ≅ markedCotangent X 0)

local notation "σ" => C.prestable.marks 0
local notation "τ" => X.prestable.marks 0
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))

open scoped Manifold
open Sphere Filter Metric
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable [Smooth C.prestable.projection]

local notation "ε" => actualMarkedOpenEvaluation

theorem affine_value :
    ∃ φ : ℂ → ℂ, DifferentiableAt ℂ φ 0 ∧
      ∀ᶠ w in 𝓝 0, ∃ h : ⊤ ≤ (loc h₃ C false w).point ⁻¹ᵁ a.U.val,
        φ w = ε (loc h₃ C false w).point a.U.val h a.t := by
  let p := loc h₃ C false 0
  let D := (covered h₃ C p).choose
  have hd : D.inner p.point := (covered h₃ C p).choose_spec
  let u := coordinate h₃ D
  have hm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hd
  let t := u ∘ loc h₃ C false
  have ht : DifferentiableAt ℂ t 0 :=
    (contMDiffAt_iff_contDiffAt.mp (hm.comp 0 (loc_analytic h₃ C false 0))).differentiableAt
      (by simp)
  have h₀ : t 0 ∈ closedBall (0 : ℂ) D.r := ball_subset_closedBall (coordinate_spec h₃ D hd).1
  have h₁ : ⊤ ≤ D.point (t 0) ⁻¹ᵁ a.U.val := by
    change ⊤ ≤ D.point (coordinate h₃ D p) ⁻¹ᵁ a.U.val
    rw [(coordinate_spec h₃ D hd).2,show p = _ from loc_zero h₃ C]
    exact a.contains.ge
  refine ⟨D.readOn a.t ∘ t,(D.analytic_readOn a.t h₀ h₁).differentiableAt.comp 0 ht,?_⟩
  have ho : ∀ᶠ w in 𝓝 (0 : ℂ), D.inner (loc h₃ C false w).point :=
    (loc_analytic h₃ C false 0).continuousAt.eventually
      ((diskChart h₃ C D).open_source.eventually_mem hd)
  filter_upwards [ho,ht.continuousAt.eventually (D.on_open h₀ h₁)] with w hw hw'
  rw [Function.comp_apply,D.readOn_eq a.t hw']
  have he : D.point (t w) = (loc h₃ C false w).point := (coordinate_spec h₃ D hw).2
  exact ⟨he ▸ hw',by congr 2⟩

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

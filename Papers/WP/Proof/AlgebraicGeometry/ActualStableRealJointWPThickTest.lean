import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickIdentity

/-! A nonvanishing local test with fixed trinion labels. -/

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

variable {ι' : Type} {Y' : ι' → Family 0 (n + 1)} {B : Pieces Y' d}
    {j : Index Y'} {z : Model d} (hz : z ∈ (B j).coordinates.domain)

local notation "A₀" => B.family j
local notation "η" => StableMarkedFamilyOver.ground (A₀)
local notation "p" => FramedChart.coordinates (B j)
local notation "X₀" => StableMarkedFamilyOver.family (A₀)
local notation "τ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable X₀)
local notation "f" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable X₀)
local notation "l" => FramedChart.frames (B j) 0

include hz in
omit [Smooth C.prestable.projection] in
theorem pair_test (hn : 3 ≤ n) :
    ∃ (w : Fin 3 ↪ Fin (n + 1)) (q : (X₀).prestable.curve ⟶ C.prestable.curve)
      (he : (τ₀) 0 ≫ q = η ≫ (σ)) (δ : ℝ),
      0 < δ ∧ w 0 = 0 ∧ (∀ i, (τ₀) (w i) ≫ q = η ≫ C.prestable.marks i) ∧
      q ≫ C.prestable.projection = f ≫ η ∧
      ∀ᶠ y in 𝓝 z, δ < Complex.normSq (complexPointEval ((p).point y)
        (scalar C (A₀) s (l) q he)) ∧ (p).point y ≫ η = 𝟙 _ ∧
        (Smooth (B.curve j y).prestable.projection →
          IsIso (pullback.fst (f) ((p).point y) ≫ q)) := by
  let _ := (B j).affine
  let _ := reduced_piece B j
  obtain ⟨w,q,he,hw,hm,hi,hp,h⟩ := pair_map C (A₀) ((p).point z) hn
  let v := scalar C (A₀) s (l) q he
  let m := fun t => complexPointEval ((p).point t) v
  have hi' : 0 < Complex.normSq (m z) := Complex.normSq_pos.mpr
    (nonzero C (A₀) ((p).point z) s (l) q he hi)
  let δ := Complex.normSq (m z) / 2
  have hc : ContinuousAt m z :=
    ((show RegularNear _ z from (p).analytic z hz).self_of_nhds v).continuousAt
  have hg : ∀ᶠ t in 𝓝 z, δ < Complex.normSq (m t) :=
    ((Complex.continuous_normSq.continuousAt.comp hc).tendsto).eventually
      (lt_mem_nhds (half_lt_self hi'))
  refine ⟨w,q,he,δ,half_pos hi',hw,hm,hp,?_⟩
  filter_upwards [hg,(p).isOpen.eventually_mem hz] with y hy hy'
  exact ⟨hy,(p).ground_eq hy',h _ ((p).ground_eq hy')⟩

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

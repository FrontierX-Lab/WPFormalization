import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickUnit

/-! One lower bound for each marked cotangent in a uniformly parametrized disk. -/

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


namespace Fibre

open Tail SepTree.Cutting Metric

variable {P : Pieces Y d} {j : Index Y} {x : Model d}
    (hx : x ∈ (P j).coordinates.domain)

namespace MarkDisk

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)
local notation "base" => StableMarkedFamilyOver.family (P.family j)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections


open StableReal.Joint StableReal.Joint.Surface
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus
open Deligne.Retained Deligne.Retained.Valuation

local notation "ε" => actualMarkedOpenEvaluation
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))


variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0) {W : F.prestable.curve.Opens}
    (v : Γ(ideal (F.prestable.marks 0), W)) (p : Point B)

local notation "σ" => F.prestable.marks 0
local notation "G" => cartesianStableFamily F p
local notation "τ" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable (G)) 0
local notation "f" => pullback.fst F.prestable.projection p
local notation "l₀" => fibreFrame p r


open Physical.Holonomy.Goldman.Periods WP.V5.Local.BorderedWP
variable [Smooth (cartesianStableFamily F p).prestable.projection] [IsClosedImmersion p]
    {hr : 2 < 2 * g + n} (U : UniformizesCurves hr)
    {M : Scheme.{0}} [IsAffine M] (u : M ⟶ F.prestable.curve)
    {r₀ : ℝ} {a : ℂ → Point M}


theorem disk_weight (hp : ⊤ ≤ p ⁻¹ᵁ ((σ) ⁻¹ᵁ W)) (hr₀ : 0 < r₀)
    (h₀ : a 0 ≫ u = p ≫ (σ))
    (h : ∀ z ∈ ball (0 : ℂ) r₀, AnalyticPoints a z ∧ (a z ≫ u) ≫ F.prestable.projection = p ∧
      (∀ i : Fin n, a z ≫ u ≠ p ≫ F.prestable.marks i.succ) ∧
      ∃ h : ⊤ ≤ (a z ≫ u) ⁻¹ᵁ W, ε (a z ≫ u) W h ((inclusion (σ)).app W v) = z) :
    r₀ ^ 2 ≤ 16 * Complex.normSq (ε p ((σ) ⁻¹ᵁ W) hp (coefficient F r v)) *
      cotangentWeight hr U (F := G) (l₀) := by
  let A := atMarkDisc hr (G)
  have hy : a 0 ≫ u = A.D.point 0 ≫ f := by
    rw [A.center, h₀]
    exact (cartesianMarks_fst F.prestable.projection p F.prestable.marks
      F.prestable.section_eq 0).symm
  have hf z (hz : z ∈ ball (0 : ℂ) r₀) : ∃ b : Surface hr (retainedCurve hr (G)),
      a z ≫ u = b.point ≫ f ∧ ∀ i, b.point ≠ (retainedCurve hr (G)).prestable.marks i := by
    let b := pullback.lift (a z ≫ u) (𝟙 k) ((h z hz).2.1.trans (Category.id_comp p).symm)
    have hb : a z ≫ u = b ≫ f := (pullback.lift_fst _ _ _).symm
    refine ⟨⟨b,pullback.lift_snd _ _ _⟩,hb,?_⟩
    intro i hi
    apply (h z hz).2.2.1 i
    change b = (G).prestable.marks i.succ at hi
    rw [hb,hi]
    exact cartesianMarks_fst F.prestable.projection p F.prestable.marks F.prestable.section_eq _
  obtain ⟨t,ht,hz,he⟩ := arc u (f) A.D (h _ (mem_ball_self hr₀)).1
    (((isOpen_ball.eventually_mem (mem_ball_self (x := (0 : ℂ)) hr₀))).mono fun z hz' => by
      obtain ⟨b,hb,_⟩ := hf z hz'
      exact ⟨b.point,hb,b.ground⟩) hy
  have hW : (τ) ⁻¹ᵁ (f ⁻¹ᵁ W) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,show (τ) ≫ f = p ≫ (σ) from
      cartesianMarks_fst F.prestable.projection p F.prestable.marks F.prestable.section_eq 0]
    exact top_unique hp
  obtain ⟨c,hc⟩ := Retained.Chart.inside (G) 0 ((f) ⁻¹ᵁ W) hW
  have h₁ := unit_derivative F r v p hp A c hc ht hz (by
    filter_upwards [he,ball_mem_nhds (0 : ℂ) hr₀] with z he' hz'
    obtain ⟨h',ht'⟩ := (h z hz').2.2.2
    suffices ∃ h : ⊤ ≤ (A.D.point (t z) ≫ f) ⁻¹ᵁ W,
        ε (A.D.point (t z) ≫ f) W h ((inclusion (σ)).app W v) = z from this
    rw [← he'.2]
    exact ⟨h',ht'⟩)
  have h₂ := arc_area u U (C := (retainedCurve hr (G))) (f) hr₀ (fun z hz => (h z hz).1) hf A.D he
    ht hz
    (right_ne_zero_of_mul (h₁.trans_ne one_ne_zero))
  change Real.exp (A.logArea hr U) * Complex.normSq (deriv t 0) ≤ _ at h₂
  rw [any_weight hr U U (l₀) A c,AtMark.weight]
  have hh := congrArg Complex.normSq h₁
  rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_one] at hh
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = (2 * (Complex.normSq (ε p ((σ) ⁻¹ᵁ W) hp (coefficient F r v)) *
          Complex.normSq (A.frameValue c (l₀)))) *
          (Real.exp (A.logArea hr U) * Complex.normSq (deriv t 0) * r₀ ^ 2) := by
      conv_lhs => rhs; arg 1; rw [← mul_one (2 : ℝ), ← hh]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp h₂)
        (mul_nonneg (by norm_num) (mul_nonneg (Complex.normSq_nonneg _)
          (Complex.normSq_nonneg _)))).trans_eq ?_
      ring

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

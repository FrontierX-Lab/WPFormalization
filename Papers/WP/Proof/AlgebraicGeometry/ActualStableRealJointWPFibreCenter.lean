import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreTest

/-! A constant subtraction gives the actual conormal vector of a test function. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open Deligne.Sections Deligne.Graph Vertical
open Opposite

local notation "ε" => actualMarkedOpenEvaluation
local notation "δ" => actualValuationAtlasDerivative
local notation "res" => openCoefficientRestriction
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))
local notation "s₀" => F.prestable.marks 0
local notation "X" => F.prestable.curve
local notation "p" => F.prestable.projection

omit [Smooth F.prestable.projection] [Smooth G.prestable.projection]

variable (A : AtMark F) (x : Retained.Chart F 0)
    (r : unit K₀ ≅ markedCotangent F 0)
local notation "W" => x.U.val

theorem centered_jet (t : Γ(X, W)) (l : (W) ≤ p ⁻¹ᵁ ⊤) :
    ∃ b : Γ(K₀, ⊤), ∃ v : Γ(ideal (s₀), W),
      (show Γ(X, W) from (inclusion (s₀)).app (W) v) = t - (p).appLE ⊤ (W) l b ∧
      deriv (A.D.readOn t) 0 =
        x.psiRead (send (s₀) (𝟙 _) x.contains.ge v) * deriv (A.D.readOn x.t) 0 := by
  let b := (s₀).appLE (W) ⊤ x.contains.ge t
  let t₀ := (p).appLE ⊤ (W) l b
  have h : t - t₀ ∈ RingHom.ker (ε (s₀) (W) x.contains.ge) := by
    rw [RingHom.mem_ker, map_sub, show t₀ = (p).appLE ⊤ (W) l b from rfl, constant_read
      (F.prestable.section_eq _) _ l]
    exact sub_self ((e₀) b)
  have hc : RingHom.ker (ε (s₀) (W) x.contains.ge) = Ideal.span {x.t} := x.kernel
  rw [hc] at h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp h
  let v : Γ(ideal (s₀), W) := w • x.generator
  have hv : (show Γ(X, W) from (inclusion (s₀)).app (W) v) = x.t * w := by
    change ((inclusion (s₀)).val.app (op (W))).hom (w • x.generator) = _
    rw [map_smul]
    exact (congrArg (w * ·) x.generator_value).trans (mul_comm _ _)
  refine ⟨b, v, hv.trans hw.symm, ?_⟩
  have h₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) A.D.r := mem_closedBall_self A.D.pos.le
  have ht := (A.D.analytic_readOn x.t h₀ (A.inside x)).differentiableAt
  have hu := (A.D.analytic_readOn w h₀ (A.inside x)).differentiableAt
  have he : A.D.readOn t =ᶠ[𝓝 0] fun z => A.D.readOn x.t z * A.D.readOn w z + (e₀) b := by
    filter_upwards [A.D.on_open h₀ (A.inside x), ball_mem_nhds (0 : ℂ) A.D.pos] with z hz hz'
    rw [A.D.readOn_eq t hz, A.D.readOn_eq x.t hz, A.D.readOn_eq w hz, ← map_mul,
      ← hw, map_sub, show t₀ = (p).appLE ⊤ (W) l b from rfl, constant_read (A.D.ground_eq
        (ball_subset_closedBall hz')) _ l, sub_add_cancel]
  have hr := x.read_section (le_refl x.U) x.contains.ge v w (by
    rw [openCoefficientRestriction_refl, RingHom.id_apply]
    exact hv)
  rw [hr, he.deriv_eq, deriv_add_const, deriv_fun_mul ht hu, (A.parameter x).1, zero_mul,
    add_zero, mul_comm, A.D.readOn_eq _ (A.inside x)]
  congr 1
  suffices ∀ h : ⊤ ≤ A.D.point 0 ⁻¹ᵁ (W),
      ε (A.D.point 0) (W) h w = ε (s₀) (W) x.contains.ge w from this _
  rw [A.center]
  exact fun _ => rfl


end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

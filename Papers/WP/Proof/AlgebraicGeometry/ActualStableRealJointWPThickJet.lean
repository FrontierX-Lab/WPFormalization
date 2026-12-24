import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSend

/-! The first derivative of a marked ideal section in the actual cotangent frame. -/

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


theorem ideal_jet {F : StableMarkedCurveFamily k g (n + 1)}
    (A : AtMark F) (c : Retained.Chart F 0)
    (v : Γ(ideal (F.prestable.marks 0), c.U.val)) :
    deriv (A.D.readOn ((inclusion (F.prestable.marks 0)).app c.U.val v)) 0 =
      c.psiRead (send (F.prestable.marks 0) (𝟙 _) c.contains.ge v) *
        deriv (A.D.readOn c.t) 0 := by
  let t : Γ(F.prestable.curve, c.U.val) := (inclusion (F.prestable.marks 0)).app c.U.val v
  have h : t ∈ Ideal.span {c.t} := by
    have h' := (actualClosedIdealAffineSectionsEquiv (F.prestable.marks 0) c.U v).property
    rw [actualClosedIdealAffineSectionsEquiv_coe] at h'
    rw [← c.equation]
    exact h'
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp h
  have h₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) A.D.r := mem_closedBall_self A.D.pos.le
  have ht := (A.D.analytic_readOn c.t h₀ (A.inside c)).differentiableAt
  have hu := (A.D.analytic_readOn w h₀ (A.inside c)).differentiableAt
  have he : A.D.readOn t =ᶠ[𝓝 0] fun z => A.D.readOn c.t z * A.D.readOn w z := by
    filter_upwards [A.D.on_open h₀ (A.inside c)] with z hz
    rw [A.D.readOn_eq t hz, A.D.readOn_eq c.t hz, A.D.readOn_eq w hz,hw,map_mul]
  have hr := c.read_section (le_refl c.U) c.contains.ge v w (by
    rw [openCoefficientRestriction_refl, RingHom.id_apply]
    exact hw)
  change deriv (A.D.readOn t) 0 = _
  rw [hr,he.deriv_eq,deriv_fun_mul ht hu,(A.parameter c).1,zero_mul,add_zero,mul_comm,
    A.D.readOn_eq _ (A.inside c)]
  congr 1
  suffices ∀ h : ⊤ ≤ A.D.point 0 ⁻¹ᵁ c.U.val,
      ε (A.D.point 0) c.U.val h w =
        ε (F.prestable.marks 0) c.U.val c.contains.ge w from this _
  rw [A.center]
  exact fun _ => rfl

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

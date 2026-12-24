import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickJet

/-! A single local algebraic coefficient measures the vertical differential on all fibres. -/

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


def coefficient : Γ(B, ((σ) ⁻¹ᵁ W)) := r.inv.app (((σ) ⁻¹ᵁ W)) (send (σ) (𝟙 _) le_rfl v)

theorem coefficient_jet (hp : ⊤ ≤ p ⁻¹ᵁ ((σ) ⁻¹ᵁ W))
    (A : AtMark (G)) (c : Retained.Chart (G) 0) (hc : c.U.val ≤ f ⁻¹ᵁ W) :
    deriv (A.D.readOn ((f).appLE W c.U.val hc ((inclusion (σ)).app W v))) 0 =
      ε p (((σ) ⁻¹ᵁ W)) hp (coefficient F r v) * A.frameValue c (l₀) := by
  have he : (τ) ≫ (f) = p ≫ (σ) :=
    cartesianMarks_fst F.prestable.projection p F.prestable.marks F.prestable.section_eq 0
  let b := WP.Geometry.SectionConormal.Comparison.beta (σ) (τ) (f) p he
  let w := send (f) b hc v
  have hw : (show Γ((G).prestable.curve, c.U.val) from (inclusion (τ)).app _ w) =
      (f).appLE W c.U.val hc ((inclusion (σ)).app W v) := ideal_value _ (τ) _ p he hc v
  have ht : (l₀).hom.app ⊤ (p.appLE (((σ) ⁻¹ᵁ W)) ⊤ hp (coefficient F r v)) =
      send (τ) (𝟙 _) c.contains.ge w := by
    rw [← conormal_restrict (σ) (τ) (f) p he hc v le_rfl hp c.contains.ge,
      send_frame p _ r]
    rfl
  have hr : (e₀) ((l₀).inv.app ⊤ (send (τ) (𝟙 _) c.contains.ge w)) =
      ε p (((σ) ⁻¹ᵁ W)) hp (coefficient F r v) := by
    rw [← ht,← WP.Geometry.ModuleHomSheaf.Pullback.schemeHom_comp_apply,Iso.hom_inv_id]
    rfl
  rw [← hw,ideal_jet,← frame_applied c (l₀),hr,mul_assoc,AtMark.frameValue]

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

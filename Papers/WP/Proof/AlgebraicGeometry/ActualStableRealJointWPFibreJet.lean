import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreCenter

/-! Evaluate an ambient differential in the cotangent frame using adjunction. -/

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

variable [F.prestable.curve.IsSeparated] (M : ∀ r : F.prestable.curve,
  ActualRelativeCanonicalModuleFrame F.prestable.projection r)
    (q : F.prestable.curve) (a : conormal (F.prestable.marks 0) ≅
      (Scheme.Modules.pullback (F.prestable.marks 0)).obj
      (actualCanonicalModuleAtlasLine M)) (ha : Deligne.Adjunction.Along M (F.prestable.marks 0)
        a.hom)
local notation "Ω" => actualCanonicalModuleAtlasLine M
local notation "U" => ActualRelativeCanonicalModuleFrame.originalOpen (M q)
local notation "φ" => a.inv ≫ r.inv

include ha in
theorem pointed_jet (h : ⊤ ≤ (s₀) ⁻¹ᵁ U) (l : (W) ≤ U) (t : Γ(X, W)) :
    deriv (A.D.readOn t) 0 =
      ε (s₀) (W) x.contains.ge (actualCanonicalModuleAtlasLine_sectionFrame M l
        (δ M x.U.property l t)) * (e₀) (Omega.read M q (s₀) h (φ)) * A.frameValue x r := by
  have hb : (W) ≤ p ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  obtain ⟨b, v, hv, hd⟩ := centered_jet A x t hb
  have he := along_sub (s₀) M a ha x.U.property l x.contains.ge v
  dsimp only at hv
  rw [hv, remove_constant M x.U.property l (isAffineOpen_top _) hb] at he
  have hj := congrArg ((φ).app ⊤) he
  rw [Deligne.Graph.post, Deligne.Graph.post, Category.id_comp, Iso.hom_inv_id_assoc] at hj
  have hj' := Deligne.Graph.post (s₀) (𝟙 _) r.inv x.contains.ge v
  rw [Category.id_comp] at hj'
  have hc := Omega.eval_top M q (s₀) h (φ) l x.contains.ge (δ M x.U.property l t)
  have hk : r.inv.app ⊤ (send (s₀) (𝟙 _) x.contains.ge v) =
      (s₀).appLE (W) ⊤ x.contains.ge (actualCanonicalModuleAtlasLine_sectionFrame M l
        (δ M x.U.property l t)) * Omega.read M q (s₀) h (φ) :=
    hj'.trans (hj.trans hc)
  rw [hd, ← frame_applied x r, hk, map_mul (e₀).hom, mul_assoc, AtMark.frameValue]
  rfl

include ha in
theorem open_jet (h : ⊤ ≤ (s₀) ⁻¹ᵁ U) (l : (W) ≤ U) (t : Γ(X, U)) :
    deriv (A.D.readOn t) 0 =
      ε (s₀) (U) h (actualCanonicalModuleAtlasLine_sectionFrame M (le_refl (U))
        (δ M (M q).originalOpen_isAffine le_rfl t)) *
          (e₀) (Omega.read M q (s₀) h (φ)) * A.frameValue x r := by
  have he : A.D.readOn t =ᶠ[𝓝 0] A.D.readOn (res l t) := by
    filter_upwards [A.D.on_open (mem_closedBall_self A.D.pos.le) (A.inside x)] with z hz
    rw [A.D.readOn_eq _ hz, Coefficients.evaluation_restrict,
      A.D.readOn_eq _ (hz.trans ((A.D.point z).preimage_mono l))]
  rw [he.deriv_eq, pointed_jet A x r M q a ha h l]
  have ht := actualValuationAtlasDerivative_restrict M (M q).originalOpen_isAffine
    x.U.property l (le_refl (U)) t
  change _ = δ M x.U.property l (res l t) at ht
  rw [← ht]
  erw [actualCanonicalModuleAtlasLine_sectionFrame_restrict M (le_refl (U)) l]
  exact congrArg (fun z => z * _ * _) (Coefficients.evaluation_restrict (s₀) x.contains.ge l _)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

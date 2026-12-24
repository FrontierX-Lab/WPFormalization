import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreSmooth

/-! A fixed affine test detects the vertical frame on small pointed charts. -/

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

theorem constant_read {Y : Scheme.{0}} {f : Y ⟶ K₀} {z : K₀ ⟶ Y} (hz : z ≫ f = 𝟙 _)
    {W : Y.Opens} (hw : ⊤ ≤ z ⁻¹ᵁ W) (l : W ≤ f ⁻¹ᵁ ⊤) (a : Γ(K₀, ⊤)) :
    ε z W hw (f.appLE ⊤ W l a) = (e₀) a := by
  have he : f.appLE ⊤ W l ≫ z.appLE W ⊤ hw = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    suffices ∀ h : ⊤ ≤ (z ≫ f) ⁻¹ᵁ ⊤, (z ≫ f).appLE ⊤ ⊤ h = 𝟙 _ from this _
    rw [hz]
    intro h
    exact Scheme.Hom.id_appTop
  exact congrArg (e₀) (ConcreteCategory.congr_hom he a)

variable (x : Retained.Chart F 0) (r : unit K₀ ≅ markedCotangent F 0)

theorem frame_applied (a : Γ(markedCotangent F 0, ⊤)) :
    (e₀) (r.inv.app ⊤ a) * (x.psiUnit r : ℂ) = x.psiRead a := by
  let t : Γ(K₀, ⊤) := r.inv.app ⊤ a
  have he : t • r.hom.app ⊤ (1 : Γ(K₀, ⊤)) = a := by
    change t • (r.hom.val.app (op ⊤)).hom (1 : Γ(K₀, ⊤)) = a
    rw [← map_smul]
    change r.hom.app ⊤ (show Γ(K₀, ⊤) from t * 1) = a
    rw [mul_one]
    exact ConcreteCategory.congr_hom
      (congrArg (fun u : markedCotangent F 0 ⟶ markedCotangent F 0 => u.app ⊤)
        r.inv_hom_id) a
  change (e₀) t * (e₀) (x.psiFrame (r.hom.app ⊤ (1 : Γ(K₀, ⊤)))) = (e₀) (x.psiFrame a)
  rw [← map_mul (e₀).hom]
  exact congrArg (e₀) ((map_smul x.psiFrame t (r.hom.app ⊤ (1 : Γ(K₀, ⊤)))).symm.trans
    (congrArg x.psiFrame he))

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchEvaluation
/-! The actual marking equation is transverse on a moving smooth fibre. -/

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

open Tail SepTree.Cutting

open Metric

open Deligne.MarkTest
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {R : Type} [CommRing R] (G : StableMarkedCurveFamily (pt R) g n)
local notation "X" => G.prestable.curve
local notation "π₁" => G.prestable.projection

namespace Disk

variable {Y : Scheme.{0}} {q : Y ⟶ k} (D : Disk q)

theorem transverse (u : Y ⟶ X) [IsAffineHom u] [Mono u]
    (w : Point (pt R)) (h : u ≫ π₁ = q ≫ w)
    (U : (X).affineOpens) (hu : ⊤ ≤ (D.point 0 ≫ u) ⁻¹ᵁ U.val)
    (t : Γ(X, U.val)) (ht : (actualStableMarkingDivisorIdeal G).ideal U = Ideal.span {t})
    (hz : Patch.reading U.val t (D.point 0 ≫ u) = 0) :
    deriv (fun z => Patch.reading U.val t (D.point z ≫ u)) 0 ≠ 0 := by
  let _ : IsAffine U.val := U.property
  obtain ⟨b, hb, he, hv, hn⟩ := D.vertical_lift G u w h U hu
  have hm := coefficient_tangent G U t ht hb (fun _ => 1) w hv hn
  let f (y : Model 1) := complexPointEval (b y) (U.val.topIso.inv t)
  have hf : (fun z => Patch.reading U.val t (D.point z ≫ u)) =ᶠ[𝓝 0] f ∘ D.coord := by
    filter_upwards [he] with z hz'
    have hU : ⊤ ≤ (D.point z ≫ u) ⁻¹ᵁ U.val := by
      rw [← hz', Scheme.Hom.comp_preimage]
      simp
    rw [Patch.reading_eq t hU, actualMarkedOpenEvaluation_factorization _ _ _ _ hz']
    rfl
  have hg : HasDerivAt D.coord (fun _ => 1) 0 := by
    rw [hasDerivAt_pi]
    exact fun _ => (hasDerivAt_id' (0 : ℂ)).const_add D.c
  have ha : AnalyticAt ℂ f (D.coord 0) := hb.self_of_nhds _
  intro h₀
  rw [hf.deriv_eq, (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hg).deriv] at h₀
  apply hm
  rw [Jet.point_value]
  exact TrivSqZeroExt.ext (hf.self_of_nhds.symm.trans hz) h₀

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

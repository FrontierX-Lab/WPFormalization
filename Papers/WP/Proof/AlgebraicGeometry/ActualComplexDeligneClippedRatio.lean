import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularNear
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRootRecord

/-! A common metric cancels in the exact ratio germ at each retained center. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

open Forget.Fibre.Division
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : E × ℂ → ℝ} {c d : E × ℂ → ℂ} {x y : E} {z : ℂ}
    {w f : ℂ → ℝ} {φ : ℝ → ℝ} {P S R B : ℝ} {q : E → ℂ}

theorem Clipped.center (hf : Clipped w f φ (raw m c d) y)
    (hm : Continuous m) (hz : z ∈ tsupport w)
    (hc : AnalyticAt ℂ c (y, z)) (hd : AnalyticAt ℂ d (y, z))
    (hn : c (y, z) ≠ 0) (ht : d (y, z) ≠ 0)
    (hφ : φ =ᶠ[𝓝 (raw m c d (y, z))] id) :
    ∀ᶠ l in 𝓝 z, f l = m (y, l) + Real.log (Complex.normSq (c (y, l) / d (y, l))) := by
  have hh := raw_regular hm.continuousAt hc.continuousAt hd.continuousAt hn ht
  have hg : Tendsto (fun l => (y, l)) (𝓝 z) (𝓝 (y, z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  filter_upwards [hf z hz,hg.eventually (hh.eventually hφ),
    hg.eventually (hc.continuousAt.eventually_ne hn),
    hg.eventually (hd.continuousAt.eventually_ne ht)] with l hl hh' hn' ht'
  exact hl.trans (hh'.trans (ite_eq_right (not_or.mpr ⟨hn',ht'⟩)))

theorem Clipped.ratio {g : ℂ → ℝ} {ψ : ℝ → ℝ} {a b : E × ℂ → ℂ} {v : ℂ}
    (hf : Clipped w f φ (raw m c d) y) (hg : Clipped w g ψ (raw m a b) y)
    (hm : Continuous m) (hz : z ∈ tsupport w)
    (hc : AnalyticAt ℂ c (y, z)) (hd : AnalyticAt ℂ d (y, z))
    (ha : AnalyticAt ℂ a (y, z)) (hb : AnalyticAt ℂ b (y, z))
    (hn : c (y, z) ≠ 0) (ht : d (y, z) ≠ 0) (hu : a (y, z) ≠ 0) (hs : b (y, z) ≠ 0)
    (hφ : φ =ᶠ[𝓝 (raw m c d (y, z))] id)
    (hψ : ψ =ᶠ[𝓝 (raw m a b (y, z))] id)
    (he : c (y, z) / d (y, z) / (a (y, z) / b (y, z)) = v) :
    AtValue (f - g) z v := by
  have h₁ := (vertical_unit ⟨hc,hn⟩).1.div (vertical_unit ⟨hd,ht⟩).1 ht
  have h₂ := (vertical_unit ⟨ha,hu⟩).1.div (vertical_unit ⟨hb,hs⟩).1 hs
  exact AtValue.of_pair (fun l => m (y, l)) h₁ (div_ne_zero hn ht) h₂ (div_ne_zero hu hs)
    he (hf.center hm hz hc hd hn ht hφ) (hg.center hm hz ha hb hu hs hψ)

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

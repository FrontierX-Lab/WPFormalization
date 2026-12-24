import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleIntegral

/-! The horizontal lift, harmonic Beltrami representative and its trace are determined by germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Relative
local notation "Z₀" => (ver E 1, ver E Complex.I)

variable {f g : E → ℂ} {p : E}

theorem mixed_germ (h : f =ᶠ[𝓝 p] g) (s t : E × E) :
    mixed s t f =ᶠ[𝓝 p] mixed s t g := dz_germ s (dz_germ (mirror t) h)

theorem lift_germ (h : f =ᶠ[𝓝 p] g) (z s : E × E) :
    lift z s f =ᶠ[𝓝 p] lift z s g := by
  have he : area f =ᶠ[𝓝 p] area g := h.fun_comp Complex.exp
  exact (mixed_germ h s z).neg.div he

theorem mu_germ (h : f =ᶠ[𝓝 p] g) (z s : E × E) : mu z s f =ᶠ[𝓝 p] mu z s g :=
  dz_germ (mirror z) (lift_germ h z s)

theorem geo_germ (h : f =ᶠ[𝓝 p] g) (z s t : E × E) :
    geo z s t f =ᶠ[𝓝 p] geo z s t g :=
  (mixed_germ h s t).add ((lift_germ h z s).mul (mixed_germ h z t))

theorem beltrami_germ {φ ψ : E → ℝ} (h : φ =ᶠ[𝓝 p] ψ) (z s : E × E) :
    beltrami z s φ =ᶠ[𝓝 p] beltrami z s ψ := by
  have hc : asComplex φ =ᶠ[𝓝 p] asComplex ψ := h.fun_comp Complex.ofReal
  filter_upwards [h, mu_germ hc z s] with y hy hμ
  rw [beltrami, beltrami, hy, hμ]

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMovingDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFactoredBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSlice

/-! One bound preserves all logarithmic quotient germs above a compact fibre subset. -/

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

def raw (m : E × ℂ → ℝ) (c d : E × ℂ → ℂ) (p : E × ℂ) :=
  if c p = 0 ∨ d p = 0 then 0 else m p + Real.log (Complex.normSq (c p / d p))

def Clipped (w f : ℂ → ℝ) (φ : ℝ → ℝ) (u : E × ℂ → ℝ) (y : E) : Prop :=
  ∀ z ∈ tsupport w, ∀ᶠ l in 𝓝 z, f l = φ (u (y, l))

def Retains (φ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ q : ℝ, ‖q‖ ≤ B → φ =ᶠ[𝓝 q] id

omit [NormedSpace ℂ E] in
theorem raw_regular (hm : ContinuousAt m (x, z)) (hc : ContinuousAt c (x, z))
    (hd : ContinuousAt d (x, z)) (hn : c (x, z) ≠ 0) (ht : d (x, z) ≠ 0) :
    ContinuousAt (raw m c d) (x, z) := by
  have h₁ : ContinuousAt (fun p => Complex.normSq (c p / d p)) (x, z) :=
    Complex.continuous_normSq.continuousAt.comp (hc.div hd ht)
  refine (hm.add (h₁.log (Complex.normSq_pos.mpr (div_ne_zero hn ht)).ne')).congr ?_
  filter_upwards [hc.eventually_ne hn,hd.eventually_ne ht] with p hp hp'
  simp [raw,hp,hp']

omit [NormedSpace ℂ E] in
theorem germ_bound {K : Set ℂ} (hk : IsCompact K) (u : E × ℂ → ℝ)
    (hu : ∀ z ∈ K, ContinuousAt u (x, z)) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ z ∈ K, ∀ᶠ l in 𝓝 z, ‖u (y, l)‖ ≤ B := by
  have hi := hk.image_of_continuousOn (f := fun z => u (x, z)) fun z hz =>
    ((hu z hz).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hi.isBounded.subset_ball (0 : ℝ)
  have h (z) (hz : z ∈ K) : ∀ᶠ p in 𝓝 (x, z), ‖u p‖ ≤ B := by
    filter_upwards [(hu z hz).eventually (isOpen_ball.eventually_mem
      (hB (Set.mem_image_of_mem _ hz)))] with p hp
    rw [mem_ball,dist_zero_right] at hp
    exact hp.le
  refine ⟨B,?_⟩
  filter_upwards [along_compact hk (fun p => ∀ᶠ t in 𝓝 p, ‖u t‖ ≤ B)
    (fun z hz => (h z hz).eventually_nhds)] with y hy z hz
  exact ((continuous_const.prodMk continuous_id).tendsto z).eventually (hy z hz)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem Clipped.read {u : E × ℂ → ℝ} (hf : Clipped w f φ u y) (hφ : Retains φ B)
    (hz : z ∈ tsupport w) (hu : ∀ᶠ l in 𝓝 z, ‖u (y, l)‖ ≤ B) :
    ∀ᶠ l in 𝓝 z, f l = u (y, l) := by
  filter_upwards [hf z hz,hu] with l hl hb
  exact hl.trans (hφ _ hb).self_of_nhds

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

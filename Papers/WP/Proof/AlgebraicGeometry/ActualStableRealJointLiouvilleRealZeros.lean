import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSizeAtlas

/-! Continue a scalar vanishing on a real segment across its complex line in a convex open set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


variable {d : ℕ}
local notation "Z" => Model d × Model d

theorem real_zeros {f : ℂ → ℂ} (he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f t = 0) :
    ∃ᶠ t in 𝓝[≠] (0 : ℂ), f t = 0 := by
  have h : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  intro hn
  obtain ⟨t,ht,hq⟩ := ((he.filter_mono nhdsWithin_le_nhds).and (h.eventually hn)).exists
  exact hq ht

theorem line_zero {U : Set Z} (ho : IsOpen U) (hc : Convex ℝ U)
    {f : Z → ℂ} (hf : DifferentiableOn ℂ f U) {x : Z} (hx : x ∈ U) (v : Z)
    (he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f (x + (t : ℂ) • v) = 0)
    {a : ℂ} (ha : x + a • v ∈ U) : f (x + a • v) = 0 := by
  let l : ℂ → Z := fun z => x + z • v
  have hd : Differentiable ℂ l := by unfold l; fun_prop
  have hv : Convex ℝ (l ⁻¹' U) := by
    intro y hy z hz r s hr hs h
    have ht := hc hy hz hr hs h
    change r • (x + y • v) + s • (x + z • v) ∈ U at ht
    change x + (r • y + s • z) • v ∈ U
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,h,one_smul,← smul_assoc,← smul_assoc,
      ← add_smul] at ht
    exact ht
  have h₀ : 0 ∈ l ⁻¹' U := by simpa [l] using hx
  have hh := (hf.comp hd.differentiableOn (mapsTo_preimage l U)).analyticOnNhd
    (ho.preimage hd.continuous)
  exact hh.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0)
    analyticOnNhd_const hv.isPreconnected h₀ (real_zeros he) (show a ∈ l ⁻¹' U from ha)


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

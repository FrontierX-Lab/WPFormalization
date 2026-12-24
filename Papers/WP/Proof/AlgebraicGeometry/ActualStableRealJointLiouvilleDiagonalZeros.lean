import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleRealZeros

/-! Uniqueness on the totally real antiholomorphic diagonal by two complex line restrictions. -/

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
local notation "Δ" => diagonalMap d
local notation "cx" => complexify d
open scoped ComplexConjugate

theorem diagonal_span (z : Z) :
    ∃ u v, z = Δ u + Complex.I • Δ v := by
  obtain ⟨p,q⟩ := z
  let s : Model d := fun i => (p i + conj (q i)) / 2
  let t : Model d := fun i => Complex.I * (conj (q i) - p i) / 2
  refine ⟨(cx).symm s,(cx).symm t,?_⟩
  have ht (a b : ℂ) : a = (a + b) / 2 + Complex.I * (Complex.I * (b - a) / 2) := by
    rw [← mul_div_assoc,← mul_assoc,Complex.I_mul_I]
    ring
  apply Prod.ext
  · change p = cx ((cx).symm s) + Complex.I • cx ((cx).symm t)
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    exact funext fun i => ht (p i) (conj (q i))
  change q = reflected d (cx ((cx).symm s)) + Complex.I • reflected d (cx ((cx).symm t))
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  change q i = conj (s i) + Complex.I * conj (t i)
  simp only [s,t,map_mul,map_add,map_sub,map_div₀,map_ofNat,Complex.conj_I,
    starRingEnd_self_apply]
  rw [add_comm (conj (p i)),neg_mul,← mul_neg,neg_sub]
  exact ht (q i) (conj (p i))


theorem diagonal_zero {U : Set Z} (ho : IsOpen U) (hc : Convex ℝ U)
    {f : Z → ℂ} (hf : DifferentiableOn ℂ f U) {x : RealModel d} (hx : Δ x ∈ U)
    (he : ∀ᶠ y in 𝓝 x, f (Δ y) = 0) : ∀ z ∈ U, f z = 0 := by
  intro z hz
  obtain ⟨u,v,hv⟩ := diagonal_span (z - Δ x)
  let w := Δ u + Complex.I • Δ v
  have hw : Δ x + (1 : ℂ) • w = z := by rw [one_smul,← show z - Δ x = w from hv]; abel
  have ht : Tendsto (fun t : ℝ => Δ x + (t : ℂ) • w) (𝓝 0) (𝓝 (Δ x)) := by
    have hh : Continuous (fun t : ℝ => Δ x + (t : ℂ) • w) := by fun_prop
    simpa using hh.tendsto 0
  have ha (x u : RealModel d) :
      Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    have hh : Continuous (fun t : ℝ => x + t • u) := by fun_prop
    simpa using hh.tendsto 0
  have hb := (ha x u).eventually (eventually_eventually_nhds.mpr he)
  have hy := (ha x u).eventually ((Δ).continuous.continuousAt.eventually
    (ho.eventually_mem hx))
  rw [← hw] at hz ⊢
  apply line_zero ho hc hf hx w _ hz
  filter_upwards [hb,hy,ht.eventually (ho.eventually_mem hx)] with t hq hr' hs
  have hh : Δ x + (t : ℂ) • w = Δ (x + t • u) + ((t : ℂ) * Complex.I) • Δ v := by
    rw [map_add,map_smul,mul_smul,add_assoc,← Complex.coe_smul,← smul_add]
  rw [hh] at hs ⊢
  apply line_zero ho hc hf hr' (Δ v) _ hs
  filter_upwards [(ha (x + t • u) v).eventually hq] with s h
  rwa [Complex.coe_smul,← map_smul,← map_add]


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

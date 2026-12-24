import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCutoff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleSymbol

/-! Real parts of local holomorphic changes of frame have smooth gauge extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative


open ComplexEtale


variable {d : ℕ}
local notation "B" => (Model d × ℂ)
local notation "K" => prodJ (Hermitian.J d)
variable {p : Model d × ℂ} {F : Model d × ℂ → Model d × ℂ}
    {f g : Model d × ℂ → ℝ} {c : Model d × ℂ → ℂ}

theorem extend_germ (h : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) :
    ∃ a : B → ℝ, ContDiff ℝ ∞ a ∧ a =ᶠ[𝓝 p] f := by
  obtain ⟨a,ha,_,he⟩ := local_extension (isCompact_singleton (x := p)) f
    (fun t ht => (Set.mem_singleton_iff.mp ht).symm ▸ h)
  exact ⟨a,ha,he p rfl⟩

theorem holomorphic_conjugate (h : DifferentiableAt ℂ c p) (v : B) :
    dir (K v) (fun y => (c y).re) p = dir v (fun y => -(c y).im) p := by
  have hf := h.hasFDerivAt.restrictScalars ℝ
  have hr := Complex.reCLM.hasFDerivAt.comp p hf
  have hi := (Complex.imCLM.hasFDerivAt.comp p hf).neg
  change fderiv ℝ (Complex.reCLM ∘ c) p (K v) = fderiv ℝ (-(Complex.imCLM ∘ c)) p v
  rw [hr.fderiv,hi.fderiv]
  change (fderiv ℂ c p (Complex.I • v)).re = -(fderiv ℂ c p v).im
  rw [map_smul,smul_eq_mul,Complex.I_mul_re]

theorem gauge_of_analytic (hc : AnalyticAt ℂ c p)
    (he : ∀ᶠ y in 𝓝 p, f y + (c y).re = g (F y)) : Gauge K f g F p := by
  have hs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ c y :=
    hc.eventually_analyticAt.mono fun _ h => (h.restrictScalars (𝕜 := ℝ)).contDiffAt
  obtain ⟨a,ha,ha'⟩ := extend_germ (p := p) (f := fun y => (c y).re)
    (hs.mono fun _ hy => Complex.reCLM.contDiff.contDiffAt.comp _ hy)
  obtain ⟨b,hb,hb'⟩ := extend_germ (p := p) (f := fun y => -(c y).im)
    (hs.mono fun _ hy => (Complex.imCLM.contDiff.contDiffAt.comp _ hy).neg)
  refine ⟨a,b,ha,hb,?_,?_⟩
  · filter_upwards [he,ha'] with y hy ht
    rw [Pi.add_apply,ht]
    exact hy
  filter_upwards [ha'.eventuallyEq_nhds,hb'.eventuallyEq_nhds,hc.eventually_analyticAt]
    with y hy hz ht
  intro v
  rw [dir,dir,hy.fderiv_eq,hz.fderiv_eq]
  exact holomorphic_conjugate ht.differentiableAt v

theorem gauge_of_unit (hc : AnalyticAt ℂ c p) (hn : c p ≠ 0)
    (he : ∀ᶠ y in 𝓝 p, f y + Real.log (Complex.normSq (c y)) = g (F y)) :
    Gauge K f g F p := by
  let l := fun y => Complex.log (c y / c p)
  have hl : AnalyticAt ℂ l p := hc.div_const.clog (by
    rw [div_self hn]
    exact Complex.one_mem_slitPlane)
  let L := fun y => l y + l y + (Real.log (Complex.normSq (c p)) : ℂ)
  have hL : AnalyticAt ℂ L p := (hl.add hl).add analyticAt_const
  apply gauge_of_analytic hL
  filter_upwards [he,hc.continuousAt.eventually_ne hn] with y hy ht
  rw [← hy]
  simp only [L,l,Complex.add_re,Complex.ofReal_re,Complex.log_re,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hn),
    Complex.normSq_eq_norm_sq,Real.log_pow]
  push_cast
  ring

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

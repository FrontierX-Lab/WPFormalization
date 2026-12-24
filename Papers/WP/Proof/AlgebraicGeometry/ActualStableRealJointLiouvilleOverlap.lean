import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleMobius

/-! The canonical line transition is forced by the fibrewise developing maps. -/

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

open WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups

theorem gauge_of_density (hc : AnalyticAt ℂ c p)
    (he : ∀ᶠ y in 𝓝 p, Real.exp (f y) = Real.exp (g (F y)) * Complex.normSq (c y)) :
    Gauge K f g F p := by
  have hn : ∀ᶠ y in 𝓝 p, c y ≠ 0 := by
    filter_upwards [he] with y hy hno
    rw [hno,map_zero,mul_zero] at hy
    exact (Real.exp_pos _).ne' hy
  apply gauge_of_unit (hc.inv hn.self_of_nhds) (inv_ne_zero hn.self_of_nhds)
  filter_upwards [he,hn] with y hy ht
  have h := congrArg Real.log hy
  rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' (Complex.normSq_pos.mpr ht).ne',
    Real.log_exp] at h
  rw [h,Pi.inv_apply,Complex.normSq_inv,Real.log_inv,add_neg_cancel_right]

def fibreMap (g : B → ℂ) (y : B) (w : ℂ) := g (y.1, w)

def Charts (f : B → ℝ) (g : B → ℂ) (p : B) : Prop :=
  ∀ᶠ y in 𝓝 p, SmoothAt g y ∧ PullMetric (f y) (fibreMap g y) y.2

def Overlap (F : B → B) (a b : B → ℂ) (p : B) : Prop :=
  ∃ c : B → ℂ, AnalyticAt ℂ c p ∧ ∀ᶠ y in 𝓝 p,
    ∃ P : SL(2, ℝ), HasDerivAt (fibreMap (Prod.snd ∘ F) y) (c y) y.2 ∧
      fibreMap a y =ᶠ[𝓝 y.2]
        mobiusComplex P ∘ fibreMap b (F y) ∘ fibreMap (Prod.snd ∘ F) y

theorem gauge_of_overlap {a b : B → ℂ} (ha : Charts f a p) (hb : Charts g b (F p))
    (hd : ContinuousAt F p) (he : Overlap F a b p) : Gauge K f g F p := by
  obtain ⟨c,hc,h⟩ := he
  apply gauge_of_density hc
  filter_upwards [ha,hd.eventually hb,h] with y hy hz hyz
  obtain ⟨P,hP,hq⟩ := hyz
  exact metric_covariance P hy.2 hz.2 hP hq

variable {ι : Type} [Fintype ι] {x : Model d}
    {C : Relative.Cover ι (Hermitian.J d) x} {φ : ι → Model d × ℂ → ℝ}
    {a : ι → Model d × ℂ → ℂ}

theorem transition_of_charts (h : ∀ i z, locus C i z → Charts (φ i) (a i) (x, z))
    (he : ∀ i j z, z ∈ (C.change i j).coord.source →
      Overlap (C.change i j).F (a i) (a j) (x, z)) : Transition C φ := by
  intro i j z hz
  have hi := h i z (Or.inr ⟨j,Or.inl hz⟩)
  have hj := h j _ (Or.inr ⟨i,Or.inr ((C.change i j).coord.map_source hz)⟩)
  rw [← (C.change i j).fibre _ hz] at hj
  exact gauge_of_overlap hi hj ((C.change i j).smooth _ hz).self_of_nhds.continuousAt
    (he i j z hz)

theorem metric_of_chart {a : B → ℂ} (h : Charts f a p) : HalfPlaneMetric f p :=
  ⟨a,h⟩

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

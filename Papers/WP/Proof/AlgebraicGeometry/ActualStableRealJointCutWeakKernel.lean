import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakPair

/-! A common null direction persists when the ranks of the chart maps drop. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {x : RealModel d} {Q B T : RealModel d → Alt d 2}

def Kernel (Q B T : Alt d 2) (τ : E) :=
  (∀ v, Q ![τ, v] = 0) ∧ (∀ v, B ![τ, v] = 0) ∧ (∀ v, T ![τ, v] = 0)

theorem nonzero_persists (h : ContinuousAt Q x) {τ v : E} (hn : Q x ![τ, v] ≠ 0) :
    ∀ᶠ z : E × E in 𝓝 (x, τ), Q z.1 ![z.2, v] ≠ 0 := by
  have hc : Continuous (fun z : E × E => ![z.2, v]) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_snd
      · exact continuous_const
  exact ((h.comp continuous_fst.continuousAt).eval hc.continuousAt).eventually_ne hn

theorem null_limit (hq : ContinuousAt Q x) (hb : ContinuousAt B x) (ht : ContinuousAt T x)
    (h : ∃ᶠ y in 𝓝 x, ∃ τ, τ ≠ 0 ∧ Kernel (Q y) (B y) (T y) τ) :
    ∃ τ, τ ≠ 0 ∧ Kernel (Q x) (B x) (T x) τ := by
  by_contra hn
  have hu : ∀ᶠ y in 𝓝 x, ∀ τ ∈ sphere (0 : E) 1, ¬ Kernel (Q y) (B y) (T y) τ := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually ?_
    intro τ hτ
    have h₀ : τ ≠ 0 := by intro he; simp [he] at hτ
    by_cases h₁ : ∀ v, Q x ![τ, v] = 0
    · by_cases h₂ : ∀ v, B x ![τ, v] = 0
      · have h₃ : ¬∀ v, T x ![τ, v] = 0 := fun he => hn ⟨τ, h₀, h₁, h₂, he⟩
        obtain ⟨v, hv⟩ := not_forall.mp h₃
        filter_upwards [nonzero_persists ht (τ := τ) (v := v) hv] with z hz he using hz (he.2.2 v)
      obtain ⟨v, hv⟩ := not_forall.mp h₂
      filter_upwards [nonzero_persists hb (τ := τ) (v := v) hv] with z hz he using hz (he.2.1 v)
    obtain ⟨v, hv⟩ := not_forall.mp h₁
    filter_upwards [nonzero_persists hq (τ := τ) (v := v) hv] with z hz he using hz (he.1 v)
  obtain ⟨y, ⟨τ, hτ, hd⟩, hy⟩ := (h.and_eventually hu).exists
  have hz (R : Alt d 2) (hr : ∀ v, R ![τ, v] = 0) (v) : R ![‖τ‖⁻¹ • τ, v] = 0 := by
    change bilinear R (‖τ‖⁻¹ • τ) v = 0
    rw [map_smul, LinearMap.smul_apply]
    exact smul_eq_zero.mpr (Or.inr (hr _))
  refine hy (‖τ‖⁻¹ • τ) ?_ ⟨hz _ hd.1, hz _ hd.2.1, hz _ hd.2.2⟩
  rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hτ)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

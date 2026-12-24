import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkWindow

/-! An arbitrarily small analytic disk moving just one label in the original atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "D₀" => ball (0 : ℂ) 1

theorem mark_disk (hx : x ∈ U₀) (u : A (m₀ x) ⟶ C) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hs : Smooth (A (m₀ x)).prestable.projection) (W : Set V) (hW : W ∈ 𝓝 x) :
    ∃ (a : ℂ → V) (φ : ℂ → Surface hr C) (r : ℝ), 0 < r ∧
      a 0 = x ∧ φ 0 = Surface.marked hr t ∧ InjOn φ D₀ ∧
      (∀ w ∈ D₀, ∀ j, φ w = Surface.marked hr j → w = 0 ∧ j = t) ∧
      ∀ w ∈ D₀, a w ∈ W ∧ AnalyticAt ℂ a w ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ w ∧
        (sectionAt hr t).coord i ((R₀).symm (a w)) = w * r ∧
        ∃ (hw : a w ∈ U₀) (he : m₀ (a w) = m₀ x), (overPoint hr i hw he u).point = (φ w).point := by
  obtain ⟨a,φ,U,hU,h₀,_,ht,hi,h⟩ := mark_window hr i hx u t hz hs
  obtain ⟨ha,hφ,_⟩ := h 0 (mem_of_mem_nhds hU)
  have hv : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j, φ w = Surface.marked hr j → j = t := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = t
    · exact Eventually.of_forall fun _ _ => hj
    have hn : φ 0 ≠ Surface.marked hr j := by
      rw [ht]
      intro he
      exact hj (Orders.marks_injective (C := C) (congrArg Surface.point he.symm))
    exact (hφ.continuousAt.eventually (eventually_ne_nhds hn)).mono fun _ he h => (he h).elim
  have hq : ∀ᶠ w in 𝓝 (0 : ℂ), a w ∈ W := ha.continuousAt (h₀.symm ▸ hW)
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hv.and hq))
  let f (z : ℂ) := z * r
  have hf (z) (hz : z ∈ D₀) : f z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hz ⊢
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr'.le]
    exact (mul_lt_mul_of_pos_right hz hr').trans_eq (one_mul _)
  have ha' (z) : AnalyticAt ℂ f z := analyticAt_id.mul analyticAt_const
  have hfi : Injective f := fun _ _ he => mul_right_cancel₀
    (Complex.ofReal_ne_zero.mpr hr'.ne') he
  have hf₀ : f 0 = 0 := zero_mul _
  have hj : InjOn (φ ∘ f) D₀ :=
    fun _ hw _ hz e => hfi (hi (hb (hf _ hw)).1 (hb (hf _ hz)).1 e)
  have hφ₀ : (φ ∘ f) 0 = Surface.marked hr t := (congrArg φ hf₀).trans ht
  refine ⟨a ∘ f,φ ∘ f,r,hr',(congrArg a hf₀).trans h₀,hφ₀,hj,?_,?_⟩
  · intro w hw j he
    have e := (hb (hf w hw)).2.1 j he
    exact ⟨hj hw (mem_ball_self one_pos) (he.trans (e.symm ▸ hφ₀.symm)),e⟩
  intro w hw
  obtain ⟨hw',_,hq'⟩ := hb (hf w hw)
  obtain ⟨hd,hm,hz,he⟩ := h _ hw'
  exact ⟨hq',hd.comp (ha' w),hm.comp w (ha' w).contDiffAt.contMDiffAt,hz,he⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

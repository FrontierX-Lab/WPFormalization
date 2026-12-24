import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSheetEquality

/-! The trace of an alternating form is determined by its local finite charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter CategoryTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => RealModel d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "W" => Model d₀
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
open Physical Physical.SmoothCurves Physical.Boundary Weak

def Sheet.Represents (i : J₀) (v : V → ℝ) (j : J₀) (x : V)
    {J : Type} [Fintype J] (f : J → V → V) : Prop :=
  ∀ᶠ y in 𝓝 x, (∀ l, ContDiffAt ℝ 1 (f l) y ∧ f l y ∈ interior hr i) ∧
    ∀ u : V → ℝ, (∀ z, u z ≠ 0 → z ∈ tsupport v) →
      sheetSum hr i (tsupport v) u j y = ∑ l, u (f l y)

open Sheet

def sheetForm (i : J₀) (v : V → ℝ) {k : ℕ} (A : V → Alt d₀ k) (j : J₀) (x : V) :
    Alt d₀ k :=
  Classical.epsilon fun value => ∃ (J : Type) (_ : Fintype J) (f : J → V → V),
    Represents hr i v j x f ∧ value = sumPull f A x

theorem sheetForm_eq (i : J₀) (v : V → ℝ) {k : ℕ} (A : V → Alt d₀ k)
    (hA : ∀ z ∈ interior hr i, ContinuousAt A z)
    (hs : ∀ z ∈ interior hr i, z ∉ tsupport v → A z = 0)
    (j : J₀) (x : V) {J : Type} [Fintype J] (f : J → V → V)
    (hf : Represents hr i v j x f) : sheetForm hr i v A j x = sumPull f A x := by
  have h : ∃ value, ∃ (I : Type) (_ : Fintype I) (p : I → V → V),
      Represents hr i v j x p ∧ value = sumPull p A x := ⟨_,J,inferInstance,f,hf,rfl⟩
  obtain ⟨I,hI,p,hp,he⟩ := Classical.epsilon_spec h
  refine he.trans (sumPull_eq (hp.mono fun _ hy => hy.1)
    (hf.mono fun _ hy => hy.1) hA hs ?_)
  filter_upwards [hp,hf] with y hy hy' u hu
  exact (hy.2 u hu).symm.trans (hy'.2 u hu)

theorem sheetForm_family (i : J₀) (v : V → ℝ) (hc : HasCompactSupport v)
    (hi : tsupport v ⊆ (Y₀).chart i) (j : J₀) (x : V) (hx : x ∈ interior hr j) :
    ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀),
      (∀ k, (Y₀).source (e k) = j ∧ (Y₀).target (e k) = i ∧
        x ∈ (Y₀).overlap (e k) ∧ (Y₀).arrow (e k) x ∈ tsupport v) ∧
      Represents hr i v j x (fun k => (Y₀).arrow (e k)) := by
  obtain ⟨J,hJ,e,h,he⟩ := sheetSum_local hr i (tsupport v) hc hi j x hx.1
  refine ⟨J,hJ,e,h,?_⟩
  filter_upwards [he,(interior_open hr j).eventually_mem hx] with y hy hy'
  refine ⟨fun k => ?_,hy.2⟩
  have hm := (interior_on_arrow hr (e k) y (hy.1 k)).mp ((h k).1.symm ▸ hy')
  rw [(h k).2.1] at hm
  exact ⟨(((Y₀).smooth (e k)).contDiffAt
    (((Y₀).overlapOpen _).mem_nhds (hy.1 k))).of_le (by simp),hm⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

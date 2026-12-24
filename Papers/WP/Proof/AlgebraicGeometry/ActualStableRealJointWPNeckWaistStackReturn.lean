import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStack

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

local notation "A" => Fin d₀ → ℝ
local notation "I₁" => Fin d₀
local notation "Y" i:max y:max => Pieces.curve (Q) i y


def OrbitRead (i : J₀) (U : Set V) (y : V) (w : (Q).Orbits) : Prop :=
  y ∈ U ∧ ∃ h : y ∈ D₀ i, (Q).orbit ⟨i, y, h⟩ = w ∧
    Smooth (Y i y).prestable.projection ∧ Subsingleton (Y i y ⟶ Y i y)

theorem orbit_unique (i : J₀) {U : Set V} {γ : ℝ → (Q).Orbits} {f g : ℝ → V}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r, OrbitRead hr i U (f r) (γ r)) (h' : ∀ r, OrbitRead hr i U (g r) (γ r))
    (he : f 0 = g 0) : f = g := by
  apply free_lift_unique hr i f g hf hg _ he
  intro r
  obtain ⟨_, hx, hx', _, hs⟩ := h r
  obtain ⟨_, hy, hy', _⟩ := h' r
  exact ⟨hx, hy, hx'.trans hy'.symm, hs⟩

theorem stack_period (i : J₀) {U : Set V} (γ : (A) → (Q).Orbits)
    (hγ : ∀ j u, γ (waistShift j 1 u) = γ u)
    {b : (A) → V} (hb : Continuous b) (he : ∀ u, OrbitRead hr i U (b u) (γ u))
    (hp : ∀ j, ∃ k : ℕ, 0 < k ∧ Periodic (fun r => b (waistShift j r 0)) (k : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ ∀ j u, b (waistShift j k u) = b u := by
  choose d hd hd' using hp
  let k := ∏ j, d j
  refine ⟨k, Finset.prod_pos (fun j _ => hd j), ?_⟩
  intro j u
  obtain ⟨a, ha⟩ : d j ∣ k := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have hk : Periodic (fun r => b (waistShift j r 0)) (k : ℝ) := by
    simpa [ha, mul_comm] using (hd' j).nat_mul a
  have hm (v) : γ (waistShift j k v) = γ v := by
    have hp' : Periodic (fun r => γ (waistShift j r v)) 1 := by
      intro r
      dsimp only
      rw [add_comm r, ← waistShift_sum, hγ]
    simpa [waistShift] using hp'.nat_mul k 0
  let g := fun r : ℝ => r • u
  have hc : Continuous g := by unfold g; fun_prop
  have hc' : Continuous (fun r => waistShift j k (g r)) :=
    (waistShift_regular j).continuous.comp (hc.prodMk continuous_const)
  have he' (r) : OrbitRead hr i U (b (waistShift j k (g r))) (γ (g r)) :=
    (hm (g r)) ▸ he (waistShift j k (g r))
  have hv := orbit_unique hr i (hb.comp hc') (hb.comp hc) he' (fun r => he (g r))
    (by simpa [g, waistShift] using hk 0)
  simpa [g] using congrFun hv 1

def waistRay (r : ℝ) := Real.sin (r * (2 * Real.pi))

theorem waistRay_cont : Continuous waistRay := by unfold waistRay; fun_prop

theorem waistRay_period : Periodic waistRay 1 := by
  intro r
  rw [waistRay, waistRay, add_mul, one_mul, Real.sin_add_two_pi]

theorem waistRay_zero : waistRay 0 = 0 := by simp [waistRay]

theorem waistRay_one : waistRay (1 / 4) = 1 := by
  rw [waistRay, show (1 / 4) * (2 * Real.pi) = Real.pi / 2 by ring, Real.sin_pi_div_two]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

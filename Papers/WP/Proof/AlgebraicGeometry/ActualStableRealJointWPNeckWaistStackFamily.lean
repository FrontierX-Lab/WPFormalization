import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackReturn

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


set_option maxHeartbeats 1000000 in
-- The radial family and each coordinate circle use the same collision neighborhood.
theorem stack_family (i : J₀) {x : V} (hx : x ∈ D₀ i) (hz : transverseCoord hr t i x = 0)
    (U : Set V) (hU : U ∈ 𝓝 x) :
    ∃ V₀ ∈ 𝓝 x, ∃ W ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩),
    ∀ {Z : Type} [TopologicalSpace Z] (u : Z → V) (γ : Z → (A) → (Q).Orbits),
      Continuous u → Continuous (uncurry γ) → (∀ z j v, γ z (waistShift j 1 v) = γ z v) →
      (∀ z, u z ∈ V₀ ∧ ∃ hu : u z ∈ D₀ i, (Q).orbit ⟨i, u z, hu⟩ = γ z 0) →
      (∀ z v, γ z v ∈ W ∧ smoothPoint hr (γ z v)) →
      ∃ b : Z → (A) → V, Continuous (uncurry b) ∧ (∀ z, b z 0 = u z) ∧
        (∀ z v, OrbitRead hr i U (b z v) (γ z v)) ∧
        ∀ z, ∃ k : ℕ, 0 < k ∧ ∀ j v, b z (waistShift j k v) = b z v := by
  obtain ⟨V₀, hV, W, hW, hl⟩ := collision_family hr i hx t hz _
    (inter_mem hU (collision_free hr i hx t hz))
  refine ⟨V₀, hV, W, hW, ?_⟩
  intro Z _ u γ hu hc hp he hγ
  let α := fun (p : Z × (A)) (r : ℝ) => γ p.1 (waistRay r • p.2)
  have hc' : Continuous (uncurry α) := hc.comp
    ((continuous_fst.comp continuous_fst).prodMk ((waistRay_cont.comp continuous_snd).smul
      (continuous_snd.comp continuous_fst)))
  have hp' (p) : Periodic (α p) 1 := fun r => by unfold α; rw [waistRay_period r]
  obtain ⟨d, hd, hd₀, _, hd'⟩ := hl (u ∘ Prod.fst) α (hu.comp continuous_fst) hc' hp'
    (fun p => by simpa only [α, waistRay_zero, zero_smul, Function.comp_apply] using he p.1)
    (fun p r => hγ p.1 _)
  have hD (p r) : OrbitRead hr i U (d p r) (α p r) := by
    obtain ⟨⟨h₁', h₂⟩, ho, ho', hs⟩ := hd' p r
    exact ⟨h₁', ho, ho', hs, h₂ hs⟩
  let b := fun z v => d (z, v) (1 / 4)
  have hb : Continuous (uncurry b) := hd.comp (continuous_id.prodMk continuous_const)
  have hb' (z v) : OrbitRead hr i U (b z v) (γ z v) := by
    simpa only [b, α, waistRay_one, one_smul] using hD (z, v) (1 / 4)
  have hb₀ (z) : b z 0 = u z := by
    have hf (r) : OrbitRead hr i U (d (z, 0) r) (γ z 0) := by
      simpa only [α, smul_zero] using hD (z, 0) r
    have h₀ := orbit_unique hr i (hd.comp (continuous_const.prodMk continuous_id))
      continuous_const (γ := fun _ => γ z 0) hf (fun _ => hf 0) rfl
    exact (congrFun h₀ (1 / 4)).trans (hd₀ (z, 0))
  refine ⟨b, hb, hb₀, hb', ?_⟩
  intro z
  have hc₀ : Continuous (b z) := hb.comp (continuous_const.prodMk continuous_id)
  apply stack_period hr i (γ z) (hp z) hc₀ (hb' z)
  intro j
  let β := fun (z : Z) (r : ℝ) => γ z (waistShift j r 0)
  have hj : Continuous (fun r => waistShift j r (0 : A)) :=
    (waistShift_regular j).continuous.comp (continuous_const.prodMk continuous_id)
  have hβ : Continuous (uncurry β) := hc.comp
    (continuous_fst.prodMk (hj.comp continuous_snd))
  have hper (z) : Periodic (β z) 1 := by
    intro r
    unfold β
    rw [add_comm r, ← waistShift_sum, hp]
  obtain ⟨f, hf, hf₀, hk, hf'⟩ := hl u β hu hβ hper
    (fun y => by simpa [β, waistShift] using he y) (fun y _ => hγ y _)
  have hF (r) : OrbitRead hr i U (f z r) (β z r) := by
    obtain ⟨⟨h₁', h₂⟩, ho, ho', hs⟩ := hf' z r
    exact ⟨h₁', ho, ho', hs, h₂ hs⟩
  have hq := orbit_unique hr i (hf.comp (continuous_const.prodMk continuous_id))
    (hc₀.comp hj) hF (fun r => hb' z _)
    (by simpa [waistShift, hb₀] using hf₀ z)
  obtain ⟨k, hk₀, hk'⟩ := hk z
  change f z = (fun r => b z (waistShift j r 0)) at hq
  exact ⟨k, hk₀, hq ▸ hk'.self_of_nhds⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

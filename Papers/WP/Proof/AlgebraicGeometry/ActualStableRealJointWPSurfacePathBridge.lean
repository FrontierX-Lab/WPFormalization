import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathWalk

/-! Analytic coordinate formula for the next displacement on overlapping disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
  (hx : x ∈ (domains hr j).coordinates.domain)
  [Smooth ((domains hr).curve j x).prestable.projection]
  (S : System (Drop.forget hr) ((domains hr).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains hr) j x
local notation "X" => Surface hr Y
local notation "V" => Model (WP.dimension g n)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains hr j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization hr (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains hr) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g n) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "A₀" => stage x I
local notation "A₁" => stage x (insert k I)

set_option maxHeartbeats 550000 in
-- The two coordinate transitions use nested pullbacks of the base family.
theorem bridge (hk : k ∉ I) (ha : AnalyticAt ℂ (a k) x)
    (hz : z ∈ ball 0 (r i)) (hv : v ∈ ball 0 (r k)) (he : (p i) z = (p k) v)
    (G : F₀) (T : core → ℂ) (hT : AnalyticAt ℂ T (s₀ (x, z))) (ht : T (s₀ (x, z)) = z)
    (hg : ∀ᶠ q in 𝓝 (x, z), G q.1 ((p i) q.2) = (H i)
      (A₀ (s₀ q), T (s₀ q))) :
    ∃ T' : core → ℂ, AnalyticAt ℂ T' (s₀ (x, z)) ∧ T' (s₀ (x, z)) = z ∧
      ∀ᶠ q in 𝓝 (x, z), advance hx S k I a G q.1 ((p i) q.2) =
        (H i) (A₁ (s₀ q), T' (s₀ q)) := by
  obtain ⟨hL,hL₀,hLf⟩ := cross hx S i k hz hv he
  obtain ⟨hN,hN₀,hNf⟩ := cross hx S k i hv hz he.symm
  let B (t : core) := (A₀ t, T t)
  have hB : AnalyticAt ℂ B (s₀ (x, z)) := (stage_analytic x I _).prod hT
  have hb : B (s₀ (x, z)) = (x, z) := Prod.ext (stage_central _ _ _ _) ht
  let L := (Q k) ∘ (H i) ∘ B
  have hl : L (s₀ (x, z)) = (x, v) := by
    unfold L
    rw [Function.comp_apply, Function.comp_apply, hb]; exact hL₀
  have hL' : AnalyticAt ℂ L (s₀ (x, z)) := by
    rw [← hb] at hL
    exact hL.comp hB
  let W (t : core) := (A₁ t, (L t).2 + a k (A₁ t) - a k (L t).1)
  have hw : W (s₀ (x, z)) = (x, v) := by
    unfold W
    rw [hl, show A₁ (s₀ (x, z)) = x from stage_central _ _ _ _, add_sub_cancel_right]
  have hW : AnalyticAt ℂ W (s₀ (x, z)) := by
    have hc : AnalyticAt ℂ (a k) (A₁ (s₀ (x, z))) := by
      rw [show A₁ (s₀ (x, z)) = x from stage_central _ _ _ _]; exact ha
    have hd : AnalyticAt ℂ (a k) (L (s₀ (x, z))).1 := by rw [hl]; exact ha
    exact (stage_analytic _ _ _).prod (((analyticAt_snd.comp hL').add
      (hc.comp (stage_analytic _ _ _))).sub
        (hd.comp (f := fun t => (L t).1) (analyticAt_fst.comp hL')))
  let N := (Q i) ∘ (H k) ∘ W
  have hn : N (s₀ (x, z)) = (x, z) := by
    unfold N
    rw [Function.comp_apply, Function.comp_apply, hw]; exact hN₀
  have hN' : AnalyticAt ℂ N (s₀ (x, z)) := by
    rw [← hw] at hN
    exact hN.comp hW
  refine ⟨fun t => (N t).2, analyticAt_snd.comp hN', congrArg Prod.snd hn, ?_⟩
  have hs := (sample_smooth S i (q := (x, z)) hz).continuousAt
  have hb' := hB.continuousAt.tendsto
  have hw' := hW.continuousAt.tendsto
  rw [hb] at hb'
  rw [hw] at hw'
  filter_upwards [hg,hs.eventually (hb'.eventually hLf),hs.eventually (hw'.eventually hNf)]
    with q hq hq' hq''
  have he₀ : N (s₀ q) = (A₁ (s₀ q), (N (s₀ q)).2) := Prod.ext hq''.2 rfl
  rw [← he₀, show (H i) (N (s₀ q)) = (H k) (W (s₀ q)) from hq''.1]
  unfold advance
  split
  · rename_i h
    have h₁ : A₁ (s₀ q) = A₀ (s₀ q) := stage_skip x I _ hk h
    have h₂ : (L (s₀ q)).1 = A₀ (s₀ q) := hq'.2
    have he₁ : W (s₀ q) = L (s₀ q) := by
      unfold W
      rw [h₁, h₂, add_sub_cancel_right]
      exact Prod.ext h₂.symm rfl
    rw [he₁, hq]
    exact hq'.1.symm
  · rw [hq]; rfl

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

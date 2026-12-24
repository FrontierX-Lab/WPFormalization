import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCore

/-! A total-space inverse reads analytic families of affine points analytically. -/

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

local notation "Y" => Pieces.curve (domains hr) j x
local notation "X" => Surface hr Y
local notation "V" => Model (WP.dimension g n)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains hr j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)

theorem read_analytic {H : V × ℂ → place} {s : place → V × ℂ} {q : V × ℂ}
    (h : System.FamilyGerm (P := domains hr) (j := j) H s q)
    {e : ℕ} {y : Model e} {U : Scheme.{0}} [IsAffine U] (u : U ⟶ X₀)
    {b : Model e → Point U} (hb : AnalyticPoints b y)
    (he : b y ≫ u = H q)
    (hd : ∀ᶠ z in 𝓝 y, (b z ≫ u) ≫ pr ≫ ((domains hr).family j).ground = 𝟙 _) :
    ∃ a : Model e → V × ℂ, AnalyticAt ℂ a y ∧ a y = q ∧
      ∀ᶠ z in 𝓝 y, H (a z) = b z ≫ u := by
  obtain ⟨_, _, T, hT, l, hl, A, B, hB, _, ht, hg⟩ := h
  have hm := he.trans hg.self_of_nhds.2.symm
  obtain ⟨W, hW, i, k, c, hi, hc, hc'⟩ := Position.immersed_lift u (𝟙 _) l hb
    (Eventually.of_forall fun _ => ⟨_, (Category.comp_id _).symm⟩)
    (A.point (B q)) (by rw [Category.comp_id]; exact hm)
  rw [Category.comp_id] at hi
  let w := fun z => c z ≫ k
  have hw : AnalyticPoints w y := hc.comp k
  have hl' : ∀ᶠ z in 𝓝 y, w z ≫ l = b z ≫ u := by
    filter_upwards [hc'] with z hz
    rw [show w z = c z ≫ k from rfl, Category.assoc, ← hi, ← Category.assoc, hz]
  have ht' : ∀ᶠ z in 𝓝 y, w z ≫ l ≫ pr ≫ ((domains hr).family j).ground = 𝟙 _ := by
    filter_upwards [hd, hl'] with z hz hz'
    rw [← Category.assoc, hz', hz]
  have he' : w y = A.point (B q) := (cancel_mono l).mp (hl'.self_of_nhds.trans hm)
  have hs := A.recovers hw ht' hg.self_of_nhds.1 he'
  have he₀ : A.read (w y) = B q := by rw [he', A.read_point hg.self_of_nhds.1]
  let a := fun z => B.symm (A.read (w z))
  have ha : AnalyticAt ℂ a y := by
    rw [← he₀] at ht
    have haw : AnalyticAt ℂ (fun z => A.read (w z)) y := A.read_analytic hw
    exact ht.comp (f := fun z => A.read (w z)) haw
  have hy : a y = q := by unfold a; rw [he₀, B.left_inv hB]
  have hn := ha.continuousAt.tendsto
  rw [hy] at hn
  have hk : A.read (w y) ∈ B.target := he₀.symm ▸ B.map_source hB
  refine ⟨a, ha, hy, ?_⟩
  filter_upwards [hs, hl', hn.eventually hg,
    (A.read_analytic hw).continuousAt.eventually (B.open_target.eventually_mem hk)]
    with z hz hl₁ hl₂ hz'
  rw [← hl₂.2, show B (a z) = A.read (w z) from B.right_inv hz', ← hz.2, hl₁]

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

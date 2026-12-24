import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathHome

/-! Marked motion in an arbitrary smooth family with analytic parameter formulas. -/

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
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains hr) j y
local notation "Y₁" y:max => Surface hr (Z y)
local notation "A" y:max => above (hr := hr) (j := j) (x := y)

theorem sections (G : F₀) (h : Marks hx S Finset.univ a G)
    (hs : ∀ i l, (S.disk i).point 0 = (Y).prestable.marks l →
      ∀ᶠ y in 𝓝 x, (H i) (y, a i y) = (coords).point y ≫ (base).prestable.marks l) :
    ∀ᶠ y in 𝓝 x, ∀ l, G y (Surface.marked hr l) = (A y) (Surface.marked hr l) := by
  apply eventually_all.mpr
  intro l
  obtain ⟨i,z,hz,he⟩ := cover S (Surface.marked hr (C := Y) l)
  have h₁ := ball_subset_ball (S.disk i).small_lt.le hz
  have h₂ : (S.disk i).point z = (Y).prestable.marks l :=
    (param_point hr _ h₁).symm.trans (congrArg Surface.point he)
  have h₃ := (S.patch i).isolated z (ball_subset_closedBall h₁) l h₂
  subst z
  have ht : Tendsto (fun y => (y,(0 : ℂ))) (𝓝 x) (𝓝 (x,0)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const.tendsto
  filter_upwards [ht.eventually (h i l h₂), hs i l h₂] with y hy hy'
  rw [← he,hy,final_base,add_zero,hy']
  exact (cartesianMarks_fst _ _ _ (base).prestable.section_eq l).symm

theorem family :
    ∃ (G : F₀) (a : Fin S.size → V → ℂ), u₀ G ∧ Marks hx S Finset.univ a G ∧
      (∀ i, AnalyticAt ℂ (a i) x ∧ a i x = 0 ∧
        ∀ l, (S.disk i).point 0 = (Y).prestable.marks l →
          ∀ᶠ y in 𝓝 x, (H i) (y, a i y) = (coords).point y ≫ (base).prestable.marks l) ∧
      ∀ᶠ y in 𝓝 x, ∀ [Smooth (Z y).prestable.projection],
        ∃ J : X ≃ₜ Y₁ y, (∀ u, (A y) (J u) = G y u) ∧
          ∀ l, J (Surface.marked hr l) = Surface.marked hr l := by
  choose a ha using shift hx S
  obtain ⟨G,hG,hM⟩ := walk hx S Finset.univ a (fun i => (ha i).1) (fun i => (ha i).2.1)
  refine ⟨G,a,hG,hM,ha,?_⟩
  filter_upwards [sections hx S a G hM (fun i => (ha i).2.2),homeo hx S G hG] with y hy hy'
  intro hY
  obtain ⟨J,hJ⟩ := hy'
  exact ⟨J,hJ,fun l => above_inj ((hJ _).trans (hy l))⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

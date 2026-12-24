import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathRead

/-! Analytic displacements of all marked sections in disk coordinates. -/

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

theorem shift :
    ∃ f : V → ℂ, AnalyticAt ℂ f x ∧ f x = 0 ∧
      ∀ l : Fin n, (S.disk i).point 0 = (Y).prestable.marks l →
        ∀ᶠ y in 𝓝 x, (H i) (y,f y) = (coords).point y ≫ (base).prestable.marks l := by
  by_cases he : ∃ l, (S.disk i).point 0 = (Y).prestable.marks l
  · obtain ⟨l,hl⟩ := he
    have hg := (genuine hx S i (mem_ball_self (S.disk i).small.pos)).self_of_nhds
    let _ := (domains hr j).affine
    have hc : (coords).point x ≫ (base).prestable.marks l = (H i) (x,0) := by
      rw [through hx S i (mem_ball_self (S.disk i).small.pos),
        param_point hr _ (mem_ball_self (S.disk i).pos), hl]
      exact (cartesianMarks_fst _ _ _ (base).prestable.section_eq l).symm
    have hd : ∀ᶠ y in 𝓝 x, ((coords).point y ≫ (base).prestable.marks l) ≫ pr ≫
        ((domains hr).family j).ground = 𝟙 _ := by
      filter_upwards [(coords).isOpen.eventually_mem hx] with y hy
      rw [Category.assoc, ← Category.assoc ((base).prestable.marks _),
        (base).prestable.section_eq, Category.id_comp]
      exact (coords).ground_eq hy
    obtain ⟨F, hF, h₀, h⟩ := read_analytic hg _ ((coords).analytic x hx) hc hd
    refine ⟨fun y => (F y).2, analyticAt_snd.comp hF, congrArg Prod.snd h₀, ?_⟩
    intro t ht
    have e : t = l := Orders.marks_injective (C := Y) (ht.symm.trans hl)
    subst t
    have hn := hF.continuousAt.tendsto
    rw [h₀] at hn
    filter_upwards [h, hn.eventually hg.1, (coords).isOpen.eventually_mem hx] with y hy hu hy'
    have e : (F y).1 = y := (coords).injOn hu.1 hy' (by
      rw [← hu.2, hy, Category.assoc, (base).prestable.section_eq]
      exact Category.comp_id _)
    rwa [show (y,(F y).2) = F y from Prod.ext e.symm rfl]
  exact ⟨fun _ => 0, analyticAt_const, rfl, fun l h => (he ⟨l,h⟩).elim⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

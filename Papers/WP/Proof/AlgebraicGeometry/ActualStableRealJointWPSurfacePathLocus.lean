import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCentral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathLift

/-! The total displacement has an inverse near every point of the compact fibre. -/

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

theorem provide (G : F₀) (h : u₀ G) (u : X) :
    ∃ (B : V × ℂ → place) (t : place → V × ℂ) (z : ℂ) (w : V × X → V × ℂ) (f : place → X),
      (germ) B t (x, z) ∧ B (x, z) = u.point ≫ π₀ ∧ Tendsto w (𝓝 (x,u)) (𝓝 (x, z)) ∧
      ∀ᶠ q in 𝓝 (x,u), G q.1 q.2 = B (w q) ∧ f (G q.1 q.2) = q.2 ∧
        G q.1 q.2 ≫ pr = (coords).point q.1 := by
  obtain ⟨i,z,hz,rfl⟩ := cover S u
  obtain ⟨T,hT,ht,hg⟩ := local_identity hx S i G h hz
  have hs := sample_smooth S i (q := (x,z)) hz
  have hc := (hT.contDiffAt (n := ∞)).restrict_scalars ℝ
  obtain ⟨e,he,he'⟩ := local_inverse (hc.comp _ hs) ht
  let R := coordinate hr (C := Y) (S.disk i)
  let b := fun q : V × X => (q.1, R q.2)
  obtain ⟨hR,hR'⟩ := local_read S i hz
  have hb : Tendsto b (𝓝 (x,(p i) z)) (𝓝 (x,z)) :=
    continuousAt_fst.tendsto.prodMk_nhds (hR.comp continuousAt_snd.tendsto)
  have hw := (e.continuousAt he).tendsto
  rw [he', show (T ∘ sample S i) (x,z) = z from ht.self_of_nhds] at hw
  have hl := hw.comp hb
  have hm := (genuine hx S i hz).self_of_nhds
  refine ⟨H i,Q i,z,e ∘ b,fun u => (p i) (e.symm ((Q i) u)).2,
    hm,through hx S i hz,hl,?_⟩
  filter_upwards [hb.eventually hg,hb.eventually (e.open_source.eventually_mem he),
    continuousAt_snd.eventually hR',hl.eventually hm.2.1,hl.eventually hm.1]
    with q hq hb' ht' hq' hpr
  have h₁ : G q.1 q.2 = (H i) (e (b q)) := by
    rw [he']
    exact (congrArg (G q.1) ht'.symm).trans hq
  refine ⟨h₁, ?_, ?_⟩
  · rw [h₁,show (Q i) ((H i) (e (b q))) = e (b q) from hq',e.left_inv hb']
    exact ht'
  · rw [h₁]
    exact hpr.2.trans (congrArg (coords).point (congrArg Prod.fst (he' (b q))))

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

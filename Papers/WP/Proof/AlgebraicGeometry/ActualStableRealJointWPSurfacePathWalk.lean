import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathBase

/-! Move the base parameter one disk at a time while fixing the marking germs. -/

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

def Travels (G : F₀) : Prop :=
  ∀ i z, z ∈ ball (0 : ℂ) (r i) →
    ∃ T : core → ℂ, AnalyticAt ℂ T (sample S i (x,z)) ∧ T (sample S i (x,z)) = z ∧
      ∀ᶠ q in 𝓝 (x,z), G q.1 ((p i) q.2) = (H i)
        (stage x I (sample S i q), T (sample S i q))

def Marks (G : F₀) : Prop :=
  ∀ i l, (S.disk i).point 0 = (Y).prestable.marks l →
    ∀ᶠ q in 𝓝 (x,(0 : ℂ)), G q.1 ((p i) q.2) = (H i)
      (stage x I (sample S i q), a i (stage x I (sample S i q)) + q.2)

open scoped Classical in
def advance (G : F₀) (y : V) (u : X) : place :=
  if weights S u k = 0 then G y u else
    let b := stage x (insert k I) ((y,0), weights S u)
    let t := (Q k) (G y u)
    (H k) (b, t.2 + a k b - a k t.1)

theorem travel_empty : Travels hx S ∅ (fun _ u => u.point ≫ π₀) := by
  intro i z hz
  refine ⟨fun t => t.1.2, analyticAt_snd.comp analyticAt_fst, rfl, ?_⟩
  filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem hz)]
    with q hq
  simpa only [stage, Finset.sum_empty, zero_smul, add_zero, show (sample S i q).1.2 = q.2 by rfl]
    using (through hx S i hq).symm

theorem marks_empty (h₀ : ∀ i, a i x = 0) :
    Marks hx S ∅ a (fun _ u => u.point ≫ π₀) := by
  intro i l _
  filter_upwards [continuousAt_snd.eventually
    (ball_mem_nhds (0 : ℂ) (S.disk i).small.pos)] with q hq
  simpa only [stage, Finset.sum_empty, zero_smul, add_zero, h₀, zero_add]
    using (through hx S i hq).symm

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSpread

/-! The actual smooth fibres carry a simultaneous marked family of homeomorphisms. -/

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

theorem fibre_lift (y : V) (u : place) (h : u ≫ pr = (coords).point y) :
    ∃ p₀ : Y₁ y, (A y) p₀ = u := by
  let v : Point (Z y).prestable.curve := pullback.lift u (𝟙 K₀)
    (show u ≫ pr = (𝟙 K₀) ≫ (coords).point y by rw [h, Category.id_comp])
  exact ⟨⟨v, pullback.lift_snd _ _ _⟩, pullback.lift_fst _ _ _⟩

theorem homeo (G : F₀) (h : u₀ G) :
    ∀ᶠ y in 𝓝 x, ∀ [Smooth (Z y).prestable.projection],
      ∃ J : X ≃ₜ Y₁ y, ∀ u, (A y) (J u) = G y u := by
  filter_upwards [all_near hx S G h, injective_near hx S G h, over_near hx S G h,
    (coords).isOpen.eventually_mem hx] with y hy hi ho hy'
  intro hY
  choose J hJ using fun u => fibre_lift y (G y u) (ho u)
  have hm (u : X) : map J (𝓝 u) = 𝓝 (J u) := by
    apply Filter.map_injective (above_inj (hr := hr) (j := j) (x := y))
    rw [Filter.map_map, show (A y) ∘ J = G y from funext hJ]
    exact hy u hy' (J u) (hJ u).symm
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun u => (hm u).le
  have hp : IsOpenMap J := isOpenMap_iff_nhds_le.mpr fun u => (hm u).ge
  have hf : Function.Injective J := fun u v huv => hi
    ((hJ u).symm.trans ((congrArg (A y) huv).trans (hJ v)))
  have hs : Function.Surjective J := by
    let _ := connected hr Y
    let _ := connected hr (Z y)
    have hcl : IsClopen (range J) := ⟨(isCompact_range hc).isClosed, hp.isOpen_range⟩
    exact Set.range_eq_univ.mp (hcl.eq_univ (range_nonempty _))
  exact ⟨(Equiv.ofBijective J ⟨hf,hs⟩).toHomeomorphOfContinuousOpen hc hp,hJ⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

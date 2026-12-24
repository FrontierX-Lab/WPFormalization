import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathLocus

/-! Compactness and separation give simultaneous injectivity on the nearby fibres. -/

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

theorem injective_near (G : F₀) (h : u₀ G) : ∀ᶠ y in 𝓝 x, Function.Injective (G y) := by
  have hin : ∀ᶠ y in 𝓝 x, ∀ u ∈ (Set.univ : Set (X × X)), G y u.1 = G y u.2 → u.1 = u.2 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨u,v⟩ _
    obtain ⟨B,t,z,w,f,hb,hb₀,hw,hf⟩ := provide hx S G h u
    let a := fun q : V × X × X => (q.1,q.2.1)
    let b := fun q : V × X × X => (q.1,q.2.2)
    have ha : Tendsto a (𝓝 (x,u,v)) (𝓝 (x,u)) :=
      (continuous_fst.prodMk continuous_snd.fst).tendsto _
    have he : Tendsto b (𝓝 (x,u,v)) (𝓝 (x,v)) :=
      (continuous_fst.prodMk continuous_snd.snd).tendsto _
    by_cases huv : u = v
    · subst v
      filter_upwards [ha.eventually hf, he.eventually hf] with q hq hq'
      exact fun e => hq.2.1.symm.trans ((congrArg f e).trans hq'.2.1)
    obtain ⟨C,l,z',w',_,hc,hc₀,hw',hf'⟩ := provide hx S G h v
    apply le_principal_iff.mp
    apply le_iff_ultrafilter.mpr
    intro L hL
    apply le_principal_iff.mpr
    by_contra hn
    have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
    have h₀ := hb.same_limit hc ((hw.comp ha).mono_left hL) ((hw'.comp he).mono_left hL)
      (by
        filter_upwards [hh,(ha.mono_left hL).eventually hf,(he.mono_left hL).eventually hf']
          with q hq h₁ h₂
        exact h₁.1.symm.trans ((not_imp.mp hq).1.trans h₂.1))
    rw [hb₀,hc₀] at h₀
    apply huv
    apply Surface.ext
    apply pullback.hom_ext
    · exact h₀
    · exact u.ground.trans v.ground.symm
  exact hin.mono fun _ hy u v => hy (u,v) (mem_univ _)

theorem over_near (G : F₀) (h : u₀ G) :
    ∀ᶠ y in 𝓝 x, ∀ u, G y u ≫ pr = (coords).point y := by
  have hm : ∀ᶠ y in 𝓝 x, ∀ u ∈ (Set.univ : Set X), G y u ≫ pr = (coords).point y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    obtain ⟨_,_,_,_,_,_,_,_,hf⟩ := provide hx S G h u
    exact hf.mono fun _ hq => hq.2.2
  exact hm.mono fun _ hy u => hy u (mem_univ _)

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

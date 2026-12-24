import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPositionOpen

/-! Compactness makes simultaneous position tests uniform in nearby fibres. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]

open Extension
open ComplexEtale.Sheet
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion

open StableMarkedFamilyOver Brody
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "P" => domains hr
local notation "Q" => source hr
local notation "I₀" => Index (families hr)
local notation "I₁" => Index (families (stable_succ hr))
local notation "U₀" => Model (WP.dimension g n)
local notation "U₁" => Model (WP.dimension g (n + 1))
local notation "F" => forget hr
variable (j : Index (families hr))
local notation "G" => StableMarkedFamilyOver.family ((domains hr).family j)
local notation "s₀" => (P j).coordinates.point
local notation "π₀" => (G).prestable.projection
local notation "O₁" => (source hr).Orbits

variable {I : Type} (L : Filter I)
    (f : I → Point ((domains hr).family j).family.prestable.curve → Prop)
    {x : Model (WP.dimension g n)}

theorem position_compact (hx : x ∈ (P j).coordinates.domain) {K : Set (O₁)} (hk : IsCompact K)
    (h : ∀ v ∈ K, PositionOpen j L f v x) :
    ∃ V ∈ L, ∃ W ∈ 𝓝 x, ∃ B ∈ 𝓝ˢ K, ∀ a ∈ V, ∀ b ∈ W, ∀ v ∈ B, ∀ z,
      Footprint j v b z → f a z := by
  let H := {t : (I × U₀) × O₁ | ∀ z, Footprint j t.2 t.1.2 z → f t.1.1 z}
  have hh : H ∈ (L ×ˢ 𝓝 x) ×ˢ 𝓝ˢ K := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro v hv
    let M := (L ×ˢ 𝓝 x) ×ˢ 𝓝 v
    have ht : Tendsto id M M := tendsto_id
    have hu := ht.fst.fst.prodMk (ht.snd.prodMk_nhds ht.fst.snd)
    exact hu.eventually (position_orbit j L f hx (h v hv))
  obtain ⟨U,hU,B,hB,h₁⟩ := mem_prod_iff.mp hh
  obtain ⟨V,hV,W,hW,h₂⟩ := mem_prod_iff.mp hU
  exact ⟨V,hV,W,hW,B,hB,fun a ha b hb v hv =>
    h₁ (a := ((a,b),v)) ⟨h₂ ⟨ha,hb⟩,hv⟩⟩

theorem active_ordinary (hμ : FlatAtSites hr (specialSites hr) μ)
    {v : O₁} (hv : v ∈ activeCurvature hr μ) : v ∉ specialSites hr := by
  obtain ⟨⟨i,y,hy⟩,rfl⟩ := (Q).orbit_surjective v
  obtain ⟨h₁,h₂⟩ := active_regular hr hμ i hy hv
  rintro (hn | hm)
  · exact ((F).mem_nodeLocus i hy).mp hn h₁
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hm
  exact h₂ t (((F).zero_iff hr i t hy).mpr (((F).mem_retainedSite t i hy).mp ht))

theorem flat_near (hμ : FlatAtSites hr (specialSites hr) μ) (hx : x ∈ (P j).coordinates.domain)
    (u : Special (G) (s₀ x)) (A : ModelAt (G) u.val) :
    ∃ V ∈ around A.m, ∀ᶠ b in 𝓝 x, ∀ w ∈ V, ∀ v, Footprint j v b (w ≫ A.j) →
      v ∉ activeCurvature hr μ := by
  let _ := (P j).affine
  let R := fun (w : Point A.W) (z : Point (G).prestable.curve) => w ≫ A.j ≠ z
  have h : ∀ v ∈ activeCurvature hr μ, PositionOpen j (around A.m) R v x := by
    intro v hv I l a ha z w _ he hz
    apply Ultrafilter.frequently_iff_eventually.mp
    intro hn
    have h₀ := tendsto_around.mp ha
    have hc : Converges z l u.val :=
      ⟨_,inferInstance,A.j,a,A.m,h₀,A.center,hn.mono fun _ h' => not_not.mp h'⟩
    have hu := Converges.unique (π₀) hc hz
    apply active_ordinary μ hμ hv
    apply he.mpr
    rw [← hu]
    unfold Bad
    rw [u.property.1]
    exact u.property.2
  obtain ⟨V,hV,W,hW,B,hB,h'⟩ := position_compact j (around A.m) R hx (active_compact hr μ) h
  refine ⟨V,hV,?_⟩
  filter_upwards [hW] with y hy w hw v hv ht
  exact h' w hw y hy v (subset_of_mem_nhdsSet hB ht) _ hv rfl

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

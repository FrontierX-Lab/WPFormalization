import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPosition

/-! Transfer neighborhoods of every limiting position back to nearby source orbits. -/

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
    {x : Model (WP.dimension g n)} {y : Model (WP.dimension g (n + 1))}

def PositionOpen (v : O₁) (x : U₀) :=
  ∀ (J : Type) (l : Ultrafilter J) (a : J → I), Tendsto a l L →
    ∀ (z : J → Point (G).prestable.curve) (w : Point (G).prestable.curve),
      w ≫ π₀ = s₀ x → (v ∈ specialSites hr ↔ Bad j w) → Converges z l w →
      ∀ᶠ t in (l : Filter J), f (a t) (z t)

theorem position_chart (i : I₁) (hy : y ∈ (Q i).coordinates.domain)
    (hx : x ∈ (P j).coordinates.domain)
    (h : PositionOpen j L f ((Q).orbit ⟨i, y, hy⟩) x) :
    ∀ᶠ z in L ×ˢ 𝓝 (y,x), ∀ (hz : z.2.1 ∈ (Q i).coordinates.domain) w,
      Footprint j ((Q).orbit ⟨i, z.2.1, hz⟩) z.2.2 w → f z.1 w := by
  classical
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_forall] at hh
  let _ : Nonempty (Point (G).prestable.curve) :=
    ⟨hh.exists.choose_spec.choose_spec.choose⟩
  let w := fun t : I × U₁ × U₀ => Classical.epsilon fun z =>
    ∃ ht : t.2.1 ∈ (Q i).coordinates.domain,
      Footprint j ((Q).orbit ⟨i, t.2.1, ht⟩) t.2.2 z ∧ ¬ f t.1 z
  have hw : ∀ᶠ t in (l : Filter _), ∃ ht : t.2.1 ∈ (Q i).coordinates.domain,
      Footprint j ((Q).orbit ⟨i, t.2.1, ht⟩) t.2.2 (w t) ∧ ¬ f t.1 (w t) := by
    filter_upwards [hh] with t ht
    obtain ⟨ht,z,hz,hz'⟩ := ht
    exact Classical.epsilon_spec (show ∃ z, ∃ ht : t.2.1 ∈ (Q i).coordinates.domain,
      Footprint j ((Q).orbit ⟨i, t.2.1, ht⟩) t.2.2 z ∧ ¬ f t.1 z from ⟨z,ht,hz,hz'⟩)
  have h₀ : Tendsto id l (L ×ˢ 𝓝 (y,x)) := tendsto_id.mono_left hl
  have h₂ : Tendsto Prod.snd (l : Filter (I × U₁ × U₀)) (𝓝 (y, x)) := by
    exact (tendsto_snd : Tendsto Prod.snd (L ×ˢ 𝓝 (y, x)) _).mono_left hl
  obtain ⟨z,hz,hz'⟩ := footprint_lift j i hy hx l h₂.fst_nhds h₂.snd_nhds w
    (hw.mono fun _ h' => ⟨h'.choose,h'.choose_spec.1⟩)
  have ht := h _ l Prod.fst (tendsto_fst.comp h₀) w z
    (footprint_base j hz) (footprint_special j hz) hz'
  obtain ⟨t,h₁,h₂'⟩ := (ht.and hw).exists
  exact h₂'.choose_spec.2 h₁

theorem position_orbit {v : O₁} (hx : x ∈ (P j).coordinates.domain)
    (h : PositionOpen j L f v x) :
    ∀ᶠ z in L ×ˢ 𝓝 (v,x), ∀ w, Footprint j z.2.1 z.2.2 w → f z.1 w := by
  obtain ⟨⟨i,y,hy⟩,rfl⟩ := (Q).orbit_surjective v
  obtain ⟨V,hV,T,hT,he⟩ := eventually_prod_iff.mp (position_chart j L f i hy hx h)
  obtain ⟨B,hB,C,hC,hh⟩ := mem_nhds_prod_iff.mp hT
  have hh' := Projection.orbit_window i (arrows hr) hy hB
  apply eventually_prod_iff.mpr
  refine ⟨V,hV,_,((continuous_fst.tendsto _).eventually hh').and
    ((continuous_snd.tendsto _).eventually hC),?_⟩
  rintro a ha z ⟨⟨u,hu,hu',hu''⟩,hz⟩ w hw
  exact he ha (hh (a := (u,z.2)) ⟨hu,hz⟩) hu' w (hu''.symm ▸ hw)

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBandCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyChange

/-! The actual position transported to a lower chart detects precisely the special source orbits. -/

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

def Footprint (v : O₁) (x : U₀) (z : Point (G).prestable.curve) :=
  ∃ (i : I₁) (y : U₁) (hy : y ∈ (Q i).coordinates.domain)
    (a : (P).curve ((F).onIndex i) ((F).onChart i y) ⟶ (P).curve j x),
    (Q).orbit ⟨i,y,hy⟩ = v ∧
      ((F).fixed i hy a).point ≫ pullback.fst π₀ (s₀ x) = z

def Bad (v : Point (G).prestable.curve) :=
  v o ∉ (π₀).smoothLocus ∨ ∃ i, v = (v ≫ π₀) ≫ (G).prestable.marks i

theorem footprint_base {v : O₁} {x : U₀} {z : Point (G).prestable.curve}
    (h : Footprint j v x z) : z ≫ π₀ = s₀ x := by
  obtain ⟨i,y,hy,a,_,rfl⟩ := h
  rw [Category.assoc,pullback.condition,← Category.assoc]
  have he : ((F).fixed i hy a).point ≫ pullback.snd π₀ (s₀ x) = 𝟙 _ :=
    ((F).fixed i hy a).section_eq
  rw [he,Category.id_comp]

theorem footprint_special {v : O₁} {x : U₀} {z : Point (G).prestable.curve}
    (h : Footprint j v x z) : v ∈ specialSites hr ↔ Bad j z := by
  have h₀ := footprint_base j h
  obtain ⟨i,y,hy,a,rfl,rfl⟩ := h
  let B := (F).fixed i hy a
  unfold specialSites Bad
  rw [h₀,Set.mem_union,Set.mem_iUnion,(F).mem_nodeLocus i hy]
  apply or_congr
  · apply not_congr
    refine Iff.trans ?_ (Submersion.fibre_smooth_iff (G) (s₀ x) (B.point o))
    exact ⟨fun h' => Passage.regular_target (F) i hy h' a,
      (F).regular_from_target i hy a⟩
  apply exists_congr
  intro t
  refine Iff.trans ((F).mem_retainedSite t i hy) (Iff.trans (B.point_eq_iff t).symm ?_)
  have hm : ((P).curve j x).prestable.marks t ≫ pullback.fst π₀ (s₀ x) =
      s₀ x ≫ (G).prestable.marks t :=
    cartesianMarks_fst _ _ _ (G).prestable.section_eq t
  constructor
  · intro hi
    exact (congrArg (fun u => u ≫ pullback.fst π₀ (s₀ x)) hi).trans hm
  intro hi
  apply pullback.hom_ext
  · exact hi.trans hm.symm
  exact B.section_eq.trans (((P).curve j x).prestable.section_eq t).symm

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

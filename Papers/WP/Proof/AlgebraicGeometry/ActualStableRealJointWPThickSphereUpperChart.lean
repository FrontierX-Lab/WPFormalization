import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickImages
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSeparate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickOldDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickExclude

/-! A single separated chart near every active source point. -/

noncomputable section
set_option autoImplicit false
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

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

open Clutch.Contract Extension

local notation "Pₙ" => domains h
local notation "Fₙ" => forget h
variable (hf : FlatAtSites h (specialSites h) M) (j : Index (families (stable_succ h)))
local notation "iₙ" => Projection.onIndex (Fₙ) j
local notation "Aₙ" => Pieces.family (Pₙ) (iₙ)
local notation "Hₙ" => StableMarkedFamilyOver.family (Aₙ)
local notation "base" => FramedChart.coordinates ((Pₙ) (iₙ))
local notation "Xₙ" y:max => LocalChart.point (base) (Projection.onChart (Fₙ) j y)
local notation "ρ" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (Hₙ))
local notation "m₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable (Hₙ))
local notation "b₀" => StableMarkedFamilyOver.ground (Aₙ)


include s hf
set_option maxHeartbeats 650000 in
-- The chosen trinion map need not be the same in different charts.
theorem sphere_upper_chart {x : Model d₊} (hx : x ∈ (Q₀ j).coordinates.domain)
    (hu : (Q₀).orbit ⟨j, x, hx⟩ ∈ activeCurvature h M) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 x, Smooth ((Q₀).curve j y).prestable.projection →
      Real.log (hyperbolicSquare h V₀ j y) - Real.log (M.normSq j y) ≤ b := by
  let _ := ((Pₙ) (iₙ)).affine
  let _ := reduced_piece (Pₙ) (iₙ)
  obtain ⟨h₁,h₂⟩ := active_regular h hf j hx hu
  let u := ((Fₙ).fixed j hx (𝟙 _)).point
  have ha t : u ≠ (cartesianStableFamily (Hₙ) (Xₙ x)).prestable.marks t := by
    intro h'
    exact h₂ t (((Fₙ).zero_iff h j t hx).mpr
      ((((Fₙ).fixed j hx (𝟙 _)).point_eq_iff t).mp h'))
  have hg (y) (hy : y ∈ (Q₀ j).coordinates.domain) : (Xₙ y) ≫ (b₀) = 𝟙 _ :=
    (base).ground_eq ((Fₙ).mapsChart j hy)
  obtain ⟨w,q,hq,hw,hc,hi⟩ := separate_marks (Aₙ) (Xₙ x) (hg x hx) u h₁ ha
    ((Fₙ).fixed j hx (𝟙 _)).section_eq C h
  obtain ⟨f,a,hf',ha',ht⟩ := trinion_samples C (Fₙ) j hx q hq
  have hb (y) (hy : y ∈ (Q₀ j).coordinates.domain)
      (hy' : ∀ i, (a i y).point = (Xₙ y) ≫ (m₀) i ≫ q) (i : Fin 3) :
      a (w i) y = Surface.marked h₃ i := by
    apply Surface.ext
    rw [hy',hw,← Category.assoc,hg y hy,Category.id_comp]
    rfl
  have hs (i) : f x ≠ a i x := by
    intro h'
    have he := congrArg Surface.point h'
    rw [ht.self_of_nhds.2 hx,ht.self_of_nhds.1] at he
    exact hc i he
  have ho (i) : f x ≠ Surface.marked h₃ i :=
    (hs (w i)).trans_eq (hb _ hx ht.self_of_nhds.1 i)
  obtain ⟨r,hr,hr'⟩ := exclude C f a hf' ha' ho hs
  obtain ⟨b,hb'⟩ := separated_bound V₀ C s M (f x) ho hr
  refine ⟨b,?_⟩
  filter_upwards [ht,hr',hf'.eventually hb',(Q₀ j).coordinates.isOpen.mem_nhds hx]
    with y hy ht' hy' hv hsm
  let A := (Fₙ).fixed j hv (𝟙 _)
  let R := cartesianStableFamily (Hₙ) (Xₙ y)
  obtain ⟨hR,hn⟩ := smooth_old A hsm
  let _ : Smooth R.prestable.projection := hR
  obtain ⟨J,hJ,hp⟩ := trinion_images C (Aₙ) (Xₙ y) h (hg y hv) q hq
    (hi _ (hg y hv) hR) (fun i => a i y) hy.1
  obtain ⟨D,hD,⟨α⟩⟩ := chart_disk A hn
  have h₀ := mem_ball_self (x := (0 : ℂ)) D.disk.pos
  rw [chart_same M V₀ j D.i hv (D.lands 0) α]
  apply hy' R D J (fun i => ⟨w i,(hJ _).trans (hb y hv hy.1 i)⟩) 0 h₀
    (fun i => hD.trans_ne (hn i))
  · apply Surface.ext
    rw [hp,param_point _ _ h₀,hD]
    exact (hy.2 hv).symm
  intro t h' i
  rw [hJ]
  exact ht' t h' i

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

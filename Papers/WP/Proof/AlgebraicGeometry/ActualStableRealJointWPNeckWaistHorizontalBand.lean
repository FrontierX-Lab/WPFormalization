import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalJoin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleJoin

/-! Compare the angular term of the level integral on the whole physical annulus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace Cycles.HorizontalPatch

variable {hr} {t : Fin n} {a : ℝ} {K : MeasuredCut hr t a} {δ : ℝ}

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


variable (S : Family K δ) (ρ : ℝ → ℝ)

def bandWeight (K : MeasuredCut hr t a) (ρ : ℝ → ℝ) (i : J₀) := ρ ∘ K.moment i

theorem band_change (e : Arrow S₀) (x : V) (hx : x ∈ (Y₀).overlap e)
    (hy : x ∈ interior hr ((Y₀).source e)) :
    bandWeight K ρ ((Y₀).source e) x =
      bandWeight K ρ ((Y₀).target e) ((Y₀).arrow e x) :=
  congrArg ρ (K.moment_change e x hx hy)

variable (hρ : ContDiff ℝ 1 ρ)
include hρ in
theorem band_smooth (hx : x ∈ K.strip i) :
    ContDiffAt ℝ 1 (bandWeight K ρ i) x :=
  hρ.contDiffAt.comp x (K.strip_smooth i hx)

include hρ in
theorem band_speed (hx : x ∈ K.strip i) {u : V} (hu : fderiv ℝ (K.moment i) x u = 0) :
    fderiv ℝ (bandWeight K ρ i) x u = 0 := by
  rw [bandWeight, fderiv_comp x (hρ.differentiable one_ne_zero _)
    ((K.strip_smooth i hx).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, hu, map_zero]

def radial (i : J₀) (x : V) := blendOne (K.connection i x)
  (unitAngle S i x) (bandWeight K ρ i x)

def radialBend (i : J₀) (x : V) :=
  blendTwo (K.connection i x) (unitAngle S i x) (K.bending i x) (unitBend S i x)
    (bandWeight K ρ i x) (fderiv ℝ (bandWeight K ρ i) x)

def radialLevel (c : ℝ) (i : J₀) :=
  frozen (K.N.metrics.curvature 0 i) (radialBend S ρ i) (radial S ρ i) (K.moment i) c

include hρ in
theorem radial_pair (hx : x ∈ collar S i) :
    Differentials (radial S ρ i) (radialBend S ρ i) x :=
  blend_pair (K.strip_pair i hx.1) (unit_pair S hx.2.1 hx.2.2) (band_smooth ρ hρ hx.1)

include hρ in
theorem radial_level_closed (c : ℝ) (hx : x ∈ collar S i) :
    Differentials (radialLevel S ρ c i) 0 x :=
  level_closed (scalar_closed hr K.N i hx.1.1.2) (radial_pair S ρ hρ hx)
    (K.strip_smooth i hx.1) c

include hρ in
theorem radial_direction (hx : x ∈ collar S i) (hn : liouville (Ω₁ i x) ≠ 0)
    {u : V} (ht : K.connection i x ![u] = 1) (hT : ∀ v, K.bending i x ![u, v] = 0)
    (hQ : ∀ v, (Ω₁ i x) ![u, v] = -fderiv ℝ (K.moment i) x v) :
    radial S ρ i x ![u] = 1 ∧ ∀ v, radialBend S ρ i x ![u, v] = 0 := by
  obtain ⟨h₁,h₂⟩ := unit_direction S hx.1 hx.2.2 hn hQ
  have hz : fderiv ℝ (K.moment i) x u = 0 := by
    have h := swap_pair (Ω₁ i x) u u
    rw [hQ] at h
    linarith
  obtain ⟨he,hh⟩ := blend_direction _ _ _ _ (bandWeight K ρ i x) _
    (band_speed ρ hρ hx.1 hz) (ht.trans h₁.symm) hT h₂
  exact ⟨he.trans ht,hh⟩

include hρ in
theorem radial_kernel (c d : ℝ) (hx : x ∈ collar S i) :
    ∃ τ : V, τ ≠ 0 ∧ Kernel (radialLevel S ρ c i x)
      (radialLevel S ρ d i x) (K.bending i x) τ := by
  refine null_limit (radial_level_closed S ρ hρ c hx).1 (radial_level_closed S ρ hρ d hx).1
    (K.strip_pair i hx.1).2.1 ?_
  have hn := dense_rank (sectionFN (F₁) K.waist) (C₁) K.J _ K.cuffs i x hx.1.1.2
  refine (hn.and_eventually ((collar_open S i).eventually_mem hx)).mono ?_
  rintro y ⟨hrank,hy⟩
  obtain ⟨τ,ht,hT,hQ⟩ := K.regular_turn i hy.1.1.2 hrank
    (hy.1.2.trans (half_lt_self K.positive))
  obtain ⟨hu,hv⟩ := radial_direction S ρ hρ hy hrank ht hT hQ
  have hn : τ ≠ 0 := fun ht' =>
    zero_ne_one (((K.connection i y).toAlternatingMap.map_coord_zero 0 ht').symm.trans ht)
  exact ⟨τ,hn,level_horizontal _ _ _ _ _ _ hu hQ hv,
    level_horizontal _ _ _ _ _ _ hu hQ hv,hT⟩

include hρ in
theorem radial_compatible :
    CompatibleOn (Y₀) (collar S) (radial S ρ) ∧
    CompatibleOn (Y₀) (collar S) (radialBend S ρ) := by
  constructor
  · intro e y hy hm
    unfold radial
    rw [band_change ρ e y hy hm.1.1,K.strip_fields.1 e y hy hm.1,
      (unit_compatible S).1 e y hy hm.2]
    rfl
  intro e y hy hm
  have hf : bandWeight K ρ ((Y₀).source e) =ᶠ[𝓝 y]
      bandWeight K ρ ((Y₀).target e) ∘ (Y₀).arrow e := by
    filter_upwards [((Y₀).overlapOpen e).eventually_mem hy,
      (K.strip_open _).eventually_mem hm.1] with z hz hz'
    exact band_change ρ e z hz hz'.1
  have hg := (band_smooth ρ hρ ((K.strip_change e y hy).mp hm.1)).differentiableAt one_ne_zero
  have hj := (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen e).mem_nhds hy)).differentiableAt
    (by simp)
  unfold radialBend
  rw [hf.fderiv_eq,fderiv_comp y hg hj,band_change ρ e y hy hm.1.1,
    K.strip_fields.1 e y hy hm.1,K.strip_fields.2 e y hy hm.1,
    (unit_compatible S).1 e y hy hm.2,(unit_compatible S).2 e y hy hm.2,blend_pull]

include hρ in
theorem radial_level_compatible (c : ℝ) :
    CompatibleOn (Y₀) (collar S) (radialLevel S ρ c) := by
  intro e y hy hm
  have hf : K.moment ((Y₀).source e) =ᶠ[𝓝 y] K.moment ((Y₀).target e) ∘ (Y₀).arrow e := by
    filter_upwards [((Y₀).overlapOpen e).eventually_mem hy,
      (K.strip_open _).eventually_mem hm.1] with z hz hz' using K.moment_change e z hz hz'.1
  have hg := (K.strip_smooth _ ((K.strip_change e y hy).mp hm.1)).differentiableAt one_ne_zero
  have hj := (((Y₀).smooth e).contDiffAt (((Y₀).overlapOpen e).mem_nhds hy)).differentiableAt
    (by simp)
  unfold radialLevel frozen
  rw [hf.fderiv_eq,fderiv_comp y hg hj,K.moment_change e y hy hm.1.1,
    scalar_compatible hr K.N K.height e y hy hm.1.1,(radial_compatible S ρ hρ).2 e y hy hm,
    (radial_compatible S ρ hρ).1 e y hy hm,level_change]

end Cycles.HorizontalPatch
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

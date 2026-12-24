import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRadialBand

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

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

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



def radialTest (S : K.PatchList) (j : ℕ) (δ s : ℝ) (i : J₀) :=
  (K.collar S i).indicator (fun y => K.radialCut δ i y * K.barrier j i y) -
    (K.collar S i).indicator (fun y => rise s (K.moment i y) * K.barrier j i y)

theorem radial_change (δ : ℝ) (e : Arrow S₀) (y : V) (hy : y ∈ (Y₀).overlap e) :
    K.radialCut δ ((Y₀).source e) y =
      K.radialCut δ ((Y₀).target e) ((Y₀).arrow e y) := by
  change Real.smoothTransition ((W₀ t).scaled (sectionAt hr t) δ _ y) =
    Real.smoothTransition ((W₀ t).scaled (sectionAt hr t) δ _ ((Y₀).arrow e y))
  unfold Collision.Weight.scaled
  rw [(W₀ t).invariant (sectionAt hr t) e y hy]

theorem radial_low {δ : ℝ} (hd : 0 < δ) (hx : x ∈ K.capCore δ i) :
    K.radialCut δ i x = 0 := by
  have he : (W₀ t).scaled (sectionAt hr t) δ i x ≤ 0 := by
    have h : (W₀ t).squared (sectionAt hr t) i x < δ / 4 := hx.2
    unfold Collision.Weight.scaled
    rw [div_mul_eq_mul_div,sub_nonpos,div_le_iff₀ hd]
    linarith
  exact Real.smoothTransition.zero_of_nonpos he

theorem radial_boundary (hK : ActualReflection hr₁ K.J)
    (S : K.PatchList) (j : ℕ) {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s)
    (hx : x ∈ (Y₀).chart i) (hn : x ∉ interior hr i) :
    K.radialTest S j δ s i =ᶠ[𝓝 x] 0 := by
  by_cases hf : ∃ᶠ y in 𝓝 x, y ∈ interior hr i ∧ K.barrier j i y ≠ 0
  · have hz := (K.shield_central hK (shieldSize_bounds j).1 (shieldSize_bounds j).2
      i x hx hn hf).1
    have ht := collision_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads i hx t hz
    have hl : ∀ᶠ y in 𝓝 x, y ∈ smoothOpen hr₁ i → K.moment i y < s :=
      eventually_nhdsWithin_iff.mp (ht.eventually (gt_mem_nhds hs))
    have hh : x ∈ K.capCore δ i := by
      refine ⟨hx,show (W₀ t).squared (sectionAt hr t) i x < δ / 4 from ?_⟩
      simpa [Collision.Weight.squared,hz] using (show 0 < δ / 4 by positivity)
    filter_upwards [hl,(K.core_open δ i).eventually_mem hh] with y hy he
    by_cases h : y ∈ K.collar S i
    · simp [radialTest,h,K.radial_low hd he,rise_left hs (hy h.1.1.2).le]
    simp [radialTest,h]
  rw [not_frequently] at hf
  filter_upwards [hf] with y hy
  by_cases h : y ∈ K.collar S i
  · have hz : K.barrier j i y = 0 := not_ne_iff.mp (fun hu => hy ⟨h.1.1,hu⟩)
    simp [radialTest,h,hz]
  simp [radialTest,h]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

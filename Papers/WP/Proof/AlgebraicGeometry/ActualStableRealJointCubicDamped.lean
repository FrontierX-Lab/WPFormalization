import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicResidue

/-! Control both displaced endpoints by one integrable function on the compact core. -/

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

open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)

variable (S : K.PatchList) (k : ℕ)
local notation "Sp" i:max x:max => spinEnergy K.N i (K.coreRadius i) x

def bendControl (l : b₀) :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l),
    Controlled (Sp (i₀ l) y) R (K.innerBend S k (i₀ l) y)

theorem endpoint_bound (hN : GoodPotential hr₁ K.N) (l : b₀) (hb : K.bendControl S k l) :
    ∃ b : V → ℝ, Integrable b ∧ ∀ ε,
      K.coversLayers l (fun y => K.poleError S k ε l y - K.undamped S k ε l y) b := by
  obtain ⟨R,hR,hc⟩ := hb
  obtain ⟨f,hf,hF⟩ := K.pole_majorant hN l ((‖a‖ + 1) * R)
  refine ⟨_,(hf.add hf).const_mul ‖a⁻¹‖,fun ε y hy => ?_⟩
  let i := i₀ l
  let m := K.moment i y
  have hM : ‖m‖ ≤ 1 := by
    have hm : m ∈ Set.Icc (0 : ℝ) 1 := pairMoment_bounds 0 t.succ (K.projection i y)
    rw [Real.norm_of_nonneg hm.1]
    exact hm.2
  have ht := energy_control hy.2 (hN.1 i y hy.2) (K.coreRadius i)
  have hp (u : V) : 0 ≤ (Sp i y) u :=
    (sq_nonneg _).trans ((ht.1 u).trans (le_max_left _ _))
  have hd (r : ℝ) (hu : ‖r‖ ≤ ‖a‖ + 1) :=
    hF y hy _ (((hc y hy).smul r).mono hp (mul_le_mul_of_nonneg_right hu hR))
  have h₁ := hd (a - m) ((norm_sub_le _ _).trans (by gcongr))
  have h₂ := hd (-m) (by rw [norm_neg]; exact hM.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have he := K.pole_split S k ε l y
  dsimp only at he ⊢
  rw [he,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _)

theorem cap_of_undamped (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) {ε : ℝ} (he : 0 < ε) (hN : GoodPotential hr₁ K.N)
    (hb : ∀ l, K.bendControl S k l)
    (h : ∀ l, ∃ f, Integrable f ∧ K.coversLayers l (K.undamped S k ε l) f) :
    ((ν₁) {z | a ≤ pairMoment 0 t.succ z}).toReal = capVolume hr t 0 a := by
  apply K.cap_of_pole S hK hT hS k he hN
  intro l
  obtain ⟨b,hb',hB⟩ := K.endpoint_bound S k hN l (hb l)
  obtain ⟨f,hf,hF⟩ := h l
  refine ⟨_,hb'.add hf,fun y hy => ?_⟩
  have hh := add_le_add (hB ε y hy) (hF y hy)
  exact (norm_le_norm_sub_add _ _).trans hh

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

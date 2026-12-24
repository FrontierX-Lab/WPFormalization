import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeBadGeodesicCaps
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalNonElementaryAnchor
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenAnchorChoice
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeAnchoredThreshold

/-! The full area anchor in (X.6) sits inside the actual domain hull.
The selected physical finite cap is compared to the old domain using
its own area and whole frontier length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open PrimitiveAxisBridge
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ) (x : ℍ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "S" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group
local notation "A" => OrbitSurface.area l.group
local notation "P" => (Measure.hausdorffMeasure 1 : Measure S)
local notation "p" => (fun D : Set S => ENNReal.toReal (P (frontier D)))

/-- A single true Dirichlet Green exhaustion chooses the fixed compact
anchor and its uniformly bounded perimeter charge for the original
(X.6) estimate. The statistical inputs are the same native bad caps and
finite simple-waist sides used by X.4 and X.1. -/
theorem actual_nonnelementary_anchored_isoperimetry
    (h : ℝ) (hh : 0 < h) (hNonElem : ¬ IsCyclic Γ)
    (hBadCaps : ∀ Y : Set S, A Y ≠ 0 →
      sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y ⊆ C}) < ⊤)
    (hInfinite : A univ = ⊤)
    (hFiniteSide : ∀ c : Classes.Primitive l.group,
      InjOn (π ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      ∃ z ∉ Classes.trace l.group c,
        A (connectedComponentIn (Classes.trace l.group c)ᶜ z) ≠ ⊤)
    (U : ℕ → Set S) (hU : ∀ n, IsOpen (U n)) (hConn : ∀ n, IsConnected (U n))
    (hUC : ∀ n, IsCompact (closure (U n))) (hUMono : Monotone U) (hCover : ⋃ n, U n = univ)
    (ho : ∀ n, π x ∈ U n) (u : ℕ → S → ℝ) (hMono : ∀ q, Monotone (fun n => u n q))
    (hCont : ∀ n, ContinuousOn (u n) (closure (U n) \ {π x}))
    (hBoundary : ∀ n q, q ∈ frontier (U n) → u n q = 0)
    (hPole : ∀ n, Tendsto (u n) (𝓝[≠] (π x)) atTop)
    (hHarmonic : ∀ n (z : ℍ), π z ∈ U n \ {π x} →
      HarmonicAt (realComplexLift l.group (u n)) (z : ℂ))
    (hPos : ∀ n q, q ∈ U n \ {π x} → 0 ≤ u n q) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ D : Set S, IsOpen D → IsConnected D →
      IsCompact (closure D) → π x ∈ D → HasNativeSmoothBoundary l.group D →
      V ≤ (A D).toReal → anchoredIsoperimetricCoefficient h * (A D).toReal ≤ p D := by
  obtain ⟨Λ,T,_,_,_,hTC,hTx,_,hArea,hHull⟩ :=
    exists_original_nonnelementary_hull_anchor Γ l x hNonElem
  obtain ⟨M,_,hKChoose⟩ := actual_green_exhaustion_transverse_anchored_union l.group
    (π x) U hU hConn hUC hUMono hCover ho u hMono hCont hBoundary hPole hHarmonic hPos T hTC
  let Y₀ := π '' CoreCover.coreDomain Λ
  let m := sSup (A '' {C ∈ nativeBadGeodesicCaps l.group h | Y₀ ⊆ C})
  have hMfin : m < ⊤ := hBadCaps Y₀ hArea
  refine ⟨anchoredAreaThreshold h M m.toReal, anchoredAreaThreshold_one_le _ _ _, ?_⟩
  intro D hD hDConn hDComp hx hDSmooth hLarge
  obtain ⟨K,hTK,_,hK,_,hKComp,hKSmooth,hCross,hPath,hP,_,_⟩ :=
    hKChoose D hD hDConn hDComp hx hDSmooth
  let Ω := D ∪ K
  have hTΩ : T ⊆ Ω := hTK.trans subset_union_right
  obtain ⟨hNC, hSub⟩ := hHull Ω hTΩ
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace S :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace Ω := isPathConnected_iff_pathConnectedSpace.mp
    ((hD.union hK).isConnected_iff_isPathConnected.mp hPath)
  obtain ⟨_,c,hSimple,z,_,hz,hFinite,hContain,hFrontier,hPerim,hArea⟩ :=
    actual_original_transverse_union_hull_cap_bounds_of_finite_sides Γ l Ω x D K rfl
      hInfinite hD hK (Or.inl hx) hDComp hKComp hDSmooth hKSmooth hCross hNC
      (fun c _ _ hs => hFiniteSide c hs)
  have hContain' : π '' CoreCover.coreDomain (originalDomainPSLGroup Γ l Ω x) ⊆
      closure (connectedComponentIn (Classes.trace l.group c)ᶜ z) :=
    (original_projected_axes_hull_eq Γ l Ω x) ▸ hContain
  let C := closure (connectedComponentIn (Classes.trace l.group c)ᶜ z)
  have hAnchor : Y₀ ⊆ C := hSub.trans hContain'
  have hΩComp : IsCompact (closure Ω) := by
    rw [show Ω = D ∪ K from rfl, closure_union]
    exact hDComp.union hKComp
  have hΩFinite : A Ω ≠ ⊤ :=
    ne_top_of_le_ne_top hΩComp.measure_lt_top.ne (measure_mono subset_closure)
  have hDΩ : (A D).toReal ≤ (A Ω).toReal :=
    ENNReal.toReal_mono hΩFinite (measure_mono subset_union_left)
  apply anchored_perimeter_lower_of_approximating_caps h M (A D).toReal (p D) m.toReal hh _ hLarge
  intro ε hε
  refine ⟨(A C).toReal, p C, ?_, ?_, ?_⟩
  · linarith only [hPerim.trans hP,hε]
  · linarith only [hDΩ,hP,hArea,hε]
  · intro hBad
    have hcap : C ∈ nativeBadGeodesicCaps l.group h :=
      ⟨hFinite,hBad,c,hSimple,z,hz,rfl,hFrontier⟩
    exact ENNReal.toReal_mono hMfin.ne
      (le_sSup ⟨C,⟨hcap,hAnchor⟩,rfl⟩)

end WP.V5.Local.ConformalWitness.AnchoredHull

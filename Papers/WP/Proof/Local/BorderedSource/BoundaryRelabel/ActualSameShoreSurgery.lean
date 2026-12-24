import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualSelectedReturningCorner
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualPrimitiveCuffPhase
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameShoreCornerDescentReadout

/-! Returning to the same named original shore in a piece of positive
remaining pants rank gives a genuine new disjoint cuff with smaller target count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology unitInterval
open scoped UpperHalfPlane MatrixGroups unitInterval ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.GeodesicNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification
open ConvexDomain CompleteFiniteType FreeLoops

variable {R : CofiniteSurfaceGroup}
variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
variable (F : Finset (Classes.Primitive l.group))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘
  (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
variable (hd : ∀ c ∈ F, ∀ w ∈ F, c ≠ w →
  Disjoint (Classes.trace l.group c) (Classes.trace l.group w))
variable (z : ℍ) (hz : z ∈ cutOpen l.group F)

local notation "Δ" => l.group
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hK" => pieceDomain_geodesicallyConvex Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "E" => wallEvenSL Γ C z hZ
local notation "π" => OrbitSurface.projection E
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics

set_option maxHeartbeats 1800000 in
-- The actual doubled class, both source phase choices and strict physical count all share this lift.
/-- An actual same-shore return yields a new simple original curve
disjoint from the old cut and meeting the original target fewer times. -/
theorem actual_same_shore_surgery_descends
    (hFinite : OrbitSurface.area Δ univ ≠ ⊤)
    (hArea : 2 * Real.pi < (OrbitSurface.area Γ (imageDomain Γ C)).toReal ∨
      ((OrbitSurface.area Γ (imageDomain Γ C)).toReal = 2 * Real.pi ∧
        (OriginalBD.borderedGeometry Δ F z hz hFinite hs hd).genus = 1))
    (a b : ActualSimpleOriginalCurve R.val) (hNe : curveTrace a.val ≠ curveTrace b.val)
    (c : Classes.Primitive Δ) (hc : c ∈ F)
    (hCuff : c = Classes.classOf Δ (axisToNative R.val l a.val))
    (J : ActualSignedCutReturn Δ F z c) (s : ℝ)
    (hTarget : ∀ t, J.segment t = b.val.axis (s+t)) :
    ∃ w : ActualSimpleOriginalCurve R.val,
      actualCurveTraceIntersectionCount w a = 0 ∧
      actualCurveTraceIntersectionCount w b < actualCurveTraceIntersectionCount a b ∧
      ∀ e ∈ F, Disjoint
        (OrbitSurface.projection Δ '' range w.val.axis) (Classes.trace Δ e) := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  let L := Classes.length Δ c
  let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hI hC hK hG z hZ
    (pieceDomain_finite_area Δ hFinite F z hz)
  let B := completeBorderedGeometry E hED
  let lE := completeBorderedGeometry_originalMatrixLift E hED
  let H := sourceLoopStraightening B rfl lE
  obtain ⟨u,t,N,D,M,i,e,_,_,w,hPos,hi,hCyc,hu,hURange,hPer,hInj,ht,htL,hStart,hFinish,
      _,_,_,_,hChoice,hNon,_⟩ :=
    actual_selected_same_shore_essential_corner Δ F hs hd z hz hFinite hArea c hc J
  have hUL : π (u L) = π (u 0) := by
    simpa only [Function.comp_apply,zero_add] using hPer 0
  obtain ⟨v,hV,hv,hWalk⟩ := actual_named_returning_corner_walk (π ∘ u) (π ∘ J.segment)
    ((OrbitSurface.continuous_projection E).comp hu.continuous)
    ((OrbitSurface.continuous_projection E).comp J.isometry.continuous) L t J.length
    (congrArg π hStart.symm) hFinish.symm hUL N D M (e i) i hi hCyc
  obtain ⟨q,d,f,hEnd,hInit,hDom,hFirst,hSecond,hSimple,hRead⟩ :=
    actual_returning_corner_physical_lift Δ F hs hd z hz c hc J u hu hURange t v
      ht htL hv hInj hPer hStart hFinish hV
  have hFree (p : B.curves.Primitive) :
      (WP.External.ShortLoopStraighteningGeometry.primitiveLoop B p) =
        FreeLoops.primitiveLoop E (Classes.representative E p) := by
    apply ClosedLoop.ext_map
    ext r
    rfl
  have hW := straightenedLoop_class B rfl H (essentialFrontier B N D CY)
    (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY)
    (⟨e i,hPos⟩ : EssentialCycle B N D CY)
  rw [hChoice,hFree] at hW
  rw [← hRead] at hWalk
  obtain ⟨hHyp,hActive⟩ := actual_returning_corner_tightens_inside_piece
    Δ F hs hd z hz f d hEnd hDom hSimple w hNon (ClosedLoop.unoriented_trans hW hWalk)
  have hCuffU : range u ⊆ axisLift Δ (Classes.classOf Δ (axisToNative R.val l a.val)) J.firstLift := by
    rw [← hCuff,← hURange]
  obtain ⟨p,r,ε,hε,hAffine⟩ :=
    actual_primitive_cuff_phase_on_lift Δ (axisToNative R.val l a.val) J.firstLift u hu hCuffU
  have hAffine' (x : ℝ) : u x = (p : SL(2, ℝ)) • a.val.axis (r+ε*x) := hAffine x
  let p₀ : Δ := ⟨q,pieceGroup_le Δ F z q.property⟩*p
  let x := r+ε*t
  let y := r+ε*v
  have hDiff : x ≠ y := by
    intro he
    change r+ε*t = r+ε*v at he
    rcases hε with hh | hh <;> rcases hv with hv₀ | hv₀ <;> rw [hh,hv₀] at he <;> linarith
  have hL : L = a.val.period := by
    change Classes.length Δ c = _
    rw [hCuff,Classes.length_classOf]
    rfl
  have hSize : |y-x| < a.val.period := by
    have hAbs : |y-x| = |v-t| := by
      change |(r+ε*v)-(r+ε*t)| = _
      rw [show r+ε*v-(r+ε*t) = ε*(v-t) by ring,abs_mul]
      rcases hε with h | h <;> rw [h] <;> simp
    rw [hAbs,← hL]
    rcases hv with h | h
    · rw [h,zero_sub,abs_neg,abs_of_pos ht]
      exact htL
    · rw [h,abs_of_pos (sub_pos.mpr htL)]
      linarith
  have hFirst' (x₀ : I) (hx : x₀.val ≤ 1/2) :
      f x₀ = b.val.axis (s+2*x₀.val*J.length) := (hFirst x₀ hx).trans (hTarget _)
  have hSecond' (x₀ : I) (hx : 1/2 ≤ x₀.val) :
      f x₀ = (p₀ : SL(2, ℝ)) • a.val.axis (x+(2*x₀.val-1)*(y-x)) := by
    rw [hSecond x₀ hx,hAffine']
    change (q : SL(2, ℝ)) • ((p : SL(2, ℝ)) • a.val.axis _) =
      (((⟨q,pieceGroup_le Δ F z q.property⟩ : Δ)*p : Δ) : SL(2, ℝ)) • a.val.axis _
    rw [Subgroup.coe_mul,mul_smul]
    apply congrArg (fun k => (q : SL(2, ℝ)) • ((p : SL(2, ℝ)) • a.val.axis k))
    dsimp [x,y]
    ring
  have hOrig : b.val.axis s ∈ OrbitSurface.projection Δ ⁻¹' Classes.trace Δ c := by
    have hh := J.first
    rw [hTarget 0,add_zero] at hh
    exact (projection_axisLift Δ c J.firstLift).subset (mem_image_of_mem _ hh)
  obtain ⟨w',_,hNo,hLess,hDisj⟩ :=
    actual_same_shore_corner_strict_descent_of_physical_lift l F z a b hNe c hc hCuff
      s J.length x y hDiff hSize hOrig p₀ ⟨d,pieceGroup_le Δ F z d.property⟩
      f hEnd hSimple hHyp hActive hFirst' hSecond'
  exact ⟨w',hNo,hLess,hDisj⟩

end WP.V5.BoundaryRelabelProposal

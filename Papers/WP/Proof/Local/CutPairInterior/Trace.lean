import Papers.WP.Proof.Local.CutPairInterior.CoreLoops

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CutPairInterior
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (Delta : Subgroup SL(2,ℝ)) [IsCancelSMul Delta ℍ]

/-- One literal primitive period covers its WHOLE actual original class
trace. Both arbitrary axis origin and orientation are retained. -/
theorem originalPrimitiveLoop_trace_class (u : PrimitiveAxis (DeckGroup Delta) univ) :
    (FreeLoops.primitiveLoop Delta u).trace=Classes.trace Delta (Classes.classOf Delta u) := by
  rw [Classes.trace_classOf]
  have hp : Function.Periodic (OrbitSurface.projection Delta ∘ u.axis) u.period:=by
    intro t
    have he:=u.translates t
    rw [show u.deck=deckEquiv Delta ((deckEquiv Delta).symm u.deck) from
      ((deckEquiv Delta).apply_symm_apply u.deck).symm,deckEquiv_apply] at he
    change OrbitSurface.projection Delta (u.axis (t+u.period))=OrbitSurface.projection Delta (u.axis t)
    rw [←he]
    exact OrbitSurface.projection_smul Delta ((deckEquiv Delta).symm u.deck) (u.axis t)
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨u.axis ((t:ℝ)*u.period),mem_range_self _,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    let r:=toIcoMod u.period_pos 0 t
    have hr : r∈Ico 0 u.period:=toIcoMod_mem_Ico' u.period_pos t
    let q : unitInterval:=⟨r/u.period,div_nonneg hr.1 u.period_pos.le,
      le_of_lt ((div_lt_one u.period_pos).mpr hr.2)⟩
    refine ⟨q,?_⟩
    change OrbitSurface.projection Delta (u.axis ((q:ℝ)*u.period))=OrbitSurface.projection Delta (u.axis t)
    rw [show (q:ℝ)*u.period=r from div_mul_cancel₀ r u.period_pos.ne']
    exact hp.sub_zsmul_eq (toIcoDiv u.period_pos 0 t)

/-- A genuine once-crossing pair with a simple first primitive cannot be
one unoriented class. This discharges the distinction needed to exclude cuffs. -/
theorem original_singleCrossing_classes_distinct
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hs : (FreeLoops.primitiveLoop Delta u).Simple)
    (hcross : SingleCrossing (FreeLoops.primitiveLoop Delta u) (FreeLoops.primitiveLoop Delta v)) :
    Classes.classOf Delta u≠Classes.classOf Delta v := by
  intro he
  obtain ⟨p,hint,_⟩:=hcross
  have htr : (FreeLoops.primitiveLoop Delta u).trace=(FreeLoops.primitiveLoop Delta v).trace:=by
    rw [originalPrimitiveLoop_trace_class,originalPrimitiveLoop_trace_class,he]
  rw [←htr,inter_self] at hint
  let t : unitInterval:=⟨(1:ℝ)/2,by norm_num,by norm_num⟩
  have h0 : (0:unitInterval)∈Ico (0:unitInterval) 1:=by constructor <;> norm_num
  have ht : t∈Ico (0:unitInterval) 1:=by
    constructor
    · change (0:ℝ)≤1/2
      norm_num
    · change (1:ℝ)/2<1
      norm_num
  have hzero : (FreeLoops.primitiveLoop Delta u).map 0=p:=hint.subset (mem_range_self 0)
  have hhalf : (FreeLoops.primitiveLoop Delta u).map t=p:=hint.subset (mem_range_self t)
  have hh:=congrArg Subtype.val (hs h0 ht (hzero.trans hhalf.symm))
  norm_num [t] at hh

/-- The actual primitive catalogue traces really meet, from the original
closed-loop crossing rather than an incoming catalogue-match hypothesis. -/
theorem original_singleCrossing_class_traces_meet
    (u v : PrimitiveAxis (DeckGroup Delta) univ)
    (hcross : SingleCrossing (FreeLoops.primitiveLoop Delta u) (FreeLoops.primitiveLoop Delta v)) :
    (Classes.trace Delta (Classes.classOf Delta u) ∩ Classes.trace Delta (Classes.classOf Delta v)).Nonempty := by
  obtain ⟨p,hint,_⟩:=hcross
  rw [←originalPrimitiveLoop_trace_class,←originalPrimitiveLoop_trace_class]
  exact ⟨p,hint.symm.subset (mem_singleton p)⟩

end WP.V5.Local.CutPairInterior

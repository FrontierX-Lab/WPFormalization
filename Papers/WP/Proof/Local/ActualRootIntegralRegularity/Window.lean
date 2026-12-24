import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Ratio

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootRegularity
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
open WP.V5.Spectral WP.V5.GenuineChildCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))




open WP.V5.CutEdgeReindex WP.V5.OuterAssembly WP.V5.SourceSlotRealization

/-- The original independent positive physical edge box has finite ordinary
product Lebesgue mass, including the zero-dimensional/empty-box conventions. -/
theorem finite_orderedLengthMeasure (r:ℕ)(W:ℝ):
 IsFiniteMeasure (orderedLengthMeasure r W):=by
 have he:MeasurableEmbedding (Subtype.val:PositiveLengths r→(Fin r→ℝ)):=
   MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths r)
 refine ⟨?_⟩
 rw [orderedLengthMeasure,Measure.restrict_apply_univ,positiveLengthMeasure,he.comap_apply]
 have hs:Subtype.val '' physicalBox r W⊆Icc (fun _:Fin r=>(0:ℝ)) (fun _=>W):=by
   rintro x ⟨y,hy,rfl⟩
   exact ⟨fun i=>(y.property i).le,hy⟩
 exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top

/-- Literal original source slot vector: every self-pair is substituted at
both slots; independent edge measure is not diagonal-restricted. -/
def sourceRootLengths {k:ℕ}(p:SlotPattern k)
 (y:PositiveLengths (Fintype.card p.Edge)):PositiveLengths k:=
 ⟨p.slotLengths (fun e=>y.val (edgeLab p e)),by
   intro i
   rw [source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)]
   exact y.property _⟩

theorem measurable_sourceRootLengths {k:ℕ}(p:SlotPattern k):
 Measurable (sourceRootLengths p):=by
 apply Measurable.subtype_mk
 apply Measurable.of_eval
 intro i
 have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
   p.slotLengths (fun e=>y.val (edgeLab p e)) i)=
   (fun y:PositiveLengths (Fintype.card p.Edge)=>
     y.val (WP.V5.Local.CutSlot.edgeOf (skeleton p).emptyCuspData (root p) (lab p) i)):=by
   funext y
   exact source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) y.val i
 rw [he]
 simpa only [Function.comp_def] using
   ((measurable_pi_apply _).comp
     (measurable_subtype_coe:Measurable (Subtype.val:PositiveLengths (Fintype.card p.Edge)→_)))

include hF in
/-- Original Block-p root I/V, after the exact physical slot substitution,
is genuinely Borel on its independent positive edge variables. -/
theorem measurable_source_pattern_ratio {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
   sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)):=by
 simpa only [Function.comp_def] using
   (measurable_root_ratio W0 S F hF h a k st R hR j hj f).comp (measurable_sourceRootLengths p)

end WP.V5.RootRegularity

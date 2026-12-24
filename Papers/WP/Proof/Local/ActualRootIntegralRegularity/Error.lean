import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Rebase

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





open WP.V5.CutEdgeReindex WP.V5.OuterAssembly WP.V5.SourceSlotRealization WP.V5.NativeRootBudget

theorem measurableSet_physicalBox (r:ℕ)(W:ℝ):MeasurableSet (physicalBox r W):=by
 have hm:MeasurableSet (⋂i:Fin r,{y:PositiveLengths r|y.val i≤W}):=
   MeasurableSet.iInter (fun i=>measurableSet_le
     ((measurable_pi_apply i).comp measurable_subtype_coe) measurable_const)
 convert hm using 1
 ext x
 simp only [physicalBox,Set.mem_ofPred_eq,Set.mem_iInter]

include hF in
/-- A genuine uniform-norm transfer for the original source I_f/V_root,
ONE physical Jacobian and ordinary independent edge measure. K is only an
intermediate numeric error function; this lemma does not assume or assert
the desired actual asymptotic error estimate. The norm constant precedes
ALL root types, patterns, physical vectors and Borel tests. -/
theorem actual_signed_density_error_bound
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
 ∃C0:ℝ,0≤C0 ∧∀(k:ℕ)(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k)),
   2*h+a+k≤rootCap R j+2→∀(f:BorelWindowTest R j)(C:ℝ),
   0≤C→(∀t,|f.val t|≤C)→∀(ε:ℝ)(K:PositiveLengths (Fintype.card p.Edge)→ℝ),
   0≤ε→Measurable K→
   (∀y∈physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),|K y|≤ε)→
   let μ:=orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
   let q:=fun y:PositiveLengths (Fintype.card p.Edge)=>
     (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property
       R hR j hj f/wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
       (∏e,y.val e)*K y
   Integrable q μ ∧ |∫y,q y ∂μ|≤
     C0*C*(4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))^(Fintype.card p.Edge)*ε*μ.real Set.univ:=by
 obtain ⟨C0,hC0,hBound⟩:=bounded_root_integral_volume_ratio W0 S F hF R hR j hj
 refine ⟨C0,hC0,?_⟩
 intro k p h a st hBudget f C hC hfC ε K hε hK hErr
 let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
 let μ:=orderedLengthMeasure (Fintype.card p.Edge) W
 let I:=fun y:PositiveLengths (Fintype.card p.Edge)=>
   sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property
     R hR j hj f/wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)
 let q:=fun y:PositiveLengths (Fintype.card p.Edge)=>I y*(∏e,y.val e)*K y
 let _ : IsFiniteMeasure μ:=finite_orderedLengthMeasure (Fintype.card p.Edge) W
 have hmI:Measurable I:=measurable_source_pattern_ratio W0 S F hF p h a st R hR j hj f
 have hmJ:Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>∏e,y.val e):=by fun_prop
 have hmq:Measurable q:=(hmI.mul hmJ).mul hK
 have hW:0≤W:=by dsimp [W];positivity
 have hae:∀ᵐy∂μ,y∈physicalBox (Fintype.card p.Edge) W:=
   ae_restrict_mem (measurableSet_physicalBox (Fintype.card p.Edge) W)
 have hb:∀ᵐy∂μ,‖q y‖≤C0*C*W^(Fintype.card p.Edge)*ε:=by
   filter_upwards [hae] with y hy
   have hxW:∀i,(sourceRootLengths p y).val i≤W:=by
     intro i
     change p.slotLengths (fun e=>y.val (edgeLab p e)) i≤W
     rw [source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)]
     exact hy _
   have hI:|I y|≤C0*C:=hBound h a k st (WP.V5.ExteriorSeries.positive_slots p) hBudget
     (sourceRootLengths p y).val (sourceRootLengths p y).property hxW f C hC hfC
   have hJ:|∏e,y.val e|≤W^(Fintype.card p.Edge):=by
     rw [abs_of_pos (Finset.prod_pos (fun e _=>y.property e))]
     calc
      _≤∏_e:Fin (Fintype.card p.Edge),W:=
        Finset.prod_le_prod₀ (fun e _=>(y.property e).le) (fun e _=>hy e)
      _=_:=by simp
   have he:|K y|≤ε:=hErr y hy
   simp only [q,Real.norm_eq_abs,abs_mul]
   exact mul_le_mul (mul_le_mul hI hJ (abs_nonneg _) (mul_nonneg hC0 hC)) he
     (abs_nonneg _) (mul_nonneg (mul_nonneg hC0 hC) (pow_nonneg hW _))
 refine ⟨Integrable.of_bound hmq.aestronglyMeasurable _ hb,?_⟩
 simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb

end WP.V5.RootRegularity

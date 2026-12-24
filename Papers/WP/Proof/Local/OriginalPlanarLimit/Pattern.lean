import Papers.WP.Proof.Local.OriginalPlanarLimit.Coordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators
namespace WP.V5.PlanarLimit
open WP.External WP.V5.Local WP.V5.RawFibre WP.V5.Spectral WP.V5.GenuineChildCut
open WP.V5.CompleteMean WP.V5.OriginalLeadingPattern WP.V5.RootRegularity WP.V5.NativeRootBudget
open WP.V5.OuterAssembly WP.Task2.CoefficientsWindows
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

def planarRootDensity (F:FibreFamily G)(a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(L:PositiveLengths k):ℝ:=
 (sourceWPIntegral F 0 a k st L.val L.property R hR j hj f/(2*Real.pi^2)^(a+k-3))*
 ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
 (∑s:Fin k,WP.boundaryFactor (WP.densityY lam) (L.val s)*
  ∏i∈Finset.univ.erase s,(planarCapSeries P G (L.val i) (WP.XR (WP.densityY lam))).re)

def planarTypeIntegral (F:FibreFamily G)(a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∫L:PositiveLengths k,planarRootDensity F a k st lam R hR j hj f L*(∏i,L.val i)
  ∂orderedLengthMeasure k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))

/-- Actual fixed pattern integral vanishes by the PROVED source candidate
classification, not by an integrability convention. -/
theorem fixed_pattern_integral_zero (F:FibreFamily G){k:ℕ}(p:SlotPattern k)
 (h a:ℕ)(st:WP.Stable h (a+k))
 (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fixedPatternIntegral F p h a st lam R hR j hj f=0:=by
 unfold fixedPatternIntegral
 have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
  (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
   WP.V5.Stage1.LeadingLimit.fixedModel P G (WP.V5.SourceSlotRealization.skeleton p)
    {WP.V5.SourceSlotRealization.root p} (fun _=>h) (fun _=>a) lam y.val)=fun _=>0:=by
     funext y
     rw [original_fixed_model_zero p h a hn lam y.val,mul_zero]
 rw [he,integral_zero]

/-- Pointwise actual printed density under the genuine edge-to-slot map. -/
theorem planar_integrand_comp_eq (F:FibreFamily G){k:ℕ}(p:SlotPattern k)
 (hp:p.pairs=∅)(hb:∀b∈p.blocks,b.card=1)(a:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (y:PositiveLengths (Fintype.card p.Edge)):
 (sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   wpVolume G 0 (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
   WP.V5.Stage1.LeadingLimit.fixedModel P G (WP.V5.SourceSlotRealization.skeleton p)
    {WP.V5.SourceSlotRealization.root p} (fun _=>0) (fun _=>a) lam y.val=
  planarRootDensity F a k st lam R hR j hj f (sourceRootLengths p y)*(∏i,(sourceRootLengths p y).val i):=by
 rw [←source_jacobian_slots p hp y]
 have hh:=original_planar_signed_density p hb hp F a st y lam hlam R hR j hj f
 unfold planarRootDensity
 have he:=congrArg (fun z:ℝ=>z*(∏e,y.val e)) hh
 convert he using 1;ring

/-- The actual original pattern integral becomes precisely the printed
planar I-hat density in independent labelled slot Lebesgue coordinates. -/
theorem fixed_pattern_integral_planar (F:FibreFamily G){k:ℕ}(p:SlotPattern k)
 (hp:p.pairs=∅)(hb:∀b∈p.blocks,b.card=1)(a:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fixedPatternIntegral F p 0 a st lam R hR j hj f=planarTypeIntegral F a k st lam R hR j hj f:=by
 unfold fixedPatternIntegral planarTypeIntegral
 have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
  (sourceWPIntegral F 0 a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
   wpVolume G 0 (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
   WP.V5.Stage1.LeadingLimit.fixedModel P G (WP.V5.SourceSlotRealization.skeleton p)
    {WP.V5.SourceSlotRealization.root p} (fun _=>0) (fun _=>a) lam y.val)=
  (fun y=>planarRootDensity F a k st lam R hR j hj f (sourceRootLengths p y)*
   (∏i,(sourceRootLengths p y).val i)):=by
    funext y
    exact planar_integrand_comp_eq F p hp hb a st lam hlam R hR j hj f y
 rw [he]
 exact source_slot_integral p hp _ (fun L=>planarRootDensity F a k st lam R hR j hj f L*∏i,L.val i)

end WP.V5.PlanarLimit

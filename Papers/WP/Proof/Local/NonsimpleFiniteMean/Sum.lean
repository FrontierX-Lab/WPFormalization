import Papers.WP.Proof.Local.NonsimplePatternMean.Density

/-! ALL original finite root/pattern allocations with actual AH, before
any global ambient-recording identification. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.NonsimpleFiniteMean
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.SourceUnbox
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.NonsimplePatternMean
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OriginalLeadingPattern

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- Only a finite comparison index. The intrinsic support theorem proves
that it loses no type; it is not inserted into the definition of Omega. -/
def typeRange (T:ℝ):ℕ:=⌊2*T/Real.pi⌋₊+3

def patternLimit {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 (k.factorial:ℝ)⁻¹*lam*
  (∫y:PositiveLengths (Fintype.card p.Edge),patternAverage M p h a st f T y*(∏e,y.val e)*
   fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
   ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))

def finiteAllocationLimit (lam:ℝ)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 ∑k:Fin (typeRange T),∑h:Fin (typeRange T),∑a:Fin (typeRange T),
  ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
   if st:WP.Stable h.val (a.val+k.val) then
    patternLimit M (p.exterior hb) h.val a.val st lam f T else 0 else 0

def finiteAllocationMean (g n:ℕ)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 ∑k:Fin (typeRange T),∑h:Fin (typeRange T),∑a:Fin (typeRange T),
  ∑p:FullSlotPattern k.val,if hb:p.blocks.Nonempty then
   if st:WP.Stable h.val (a.val+k.val) then
    (k.val.factorial:ℝ)⁻¹*((∫y:PositiveLengths (Fintype.card (p.exterior hb).Edge),
      patternDensity M (p.exterior hb) h.val a.val st f T g n y
      ∂orderedLengthMeasure (Fintype.card (p.exterior hb).Edge) (2*T))/(g:ℝ))
   else 0 else 0

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (N:NativeBorderedFamilySource S M)

include W0 S N in
/-- The actual intrinsic support supplies the finite root type cutoff.
No high-type tail, bound field or altered source index is assumed. -/
theorem actual_density_zero_outside_type_range {k:ℕ}(p:SlotPattern k)(h a:ℕ)
 (st:WP.Stable h (a+k))(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)
 (hout:¬(h<typeRange T ∧ a<typeRange T ∧ k<typeRange T))
 (g n:ℕ)(y:PositiveLengths (Fintype.card p.Edge)):
 patternDensity M p h a st f T g n y=0:=by
 have hm:⌊2*T/Real.pi⌋₊+1≤carrierComplexity h a k:=by
  unfold typeRange at hout
  unfold carrierComplexity
  omega
 have hmr:(⌊2*T/Real.pi⌋₊:ℝ)+1≤(carrierComplexity h a k:ℝ):=by exact_mod_cast hm
 have hlarge:2*T/Real.pi<(carrierComplexity h a k:ℝ):=
  (Nat.lt_floor_add_one (2*T/Real.pi)).trans_le hmr
 obtain ⟨K,hK,hreg⟩:=actual_pattern_regularity W0 S M N
 have hz:=((hreg p h a st f T B hf).2 y).2.2.2 hlarge
 simp only [patternDensity,hz,zero_mul]

include W0 S N in
/-- Complete finite summation of the actual AH kernel means. Every genus,
cusp label and source full pattern remains inside; no asymptotic field. -/
theorem actual_finite_allocation_mean
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>finiteAllocationMean M (gs m) (ns m) f T) atTop
  (𝓝 (finiteAllocationLimit M lam f T)):=by
 unfold finiteAllocationMean finiteAllocationLimit
 apply tendsto_finsetSum
 intro k _hk
 apply tendsto_finsetSum
 intro h _hh
 apply tendsto_finsetSum
 intro a _ha
 apply tendsto_finsetSum
 intro p _hp
 by_cases hb:p.blocks.Nonempty
 · simp only [dite_eq_left hb]
   by_cases st:WP.Stable h.val (a.val+k.val)
   · simp only [dite_eq_left st]
     simpa only [patternLimit,mul_assoc] using (actual_pattern_g_mean_tendsto W0 S M N (p.exterior hb) h.val a.val st
       gs ns hg lam hlam hd f T B (2*T) hf (mul_nonneg (by norm_num) hf.1)).const_mul ((k.val.factorial:ℝ)⁻¹)
   · simp only [dite_eq_right st]
     exact tendsto_const_nhds
 · simp only [dite_eq_right hb]
   exact tendsto_const_nhds

end WP.V5.NonsimpleFiniteMean

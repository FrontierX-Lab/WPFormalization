import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Source
import Papers.WP.Proof.Local.NonsimplePatternMean.Kernel
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v w
namespace WP.V5.DenseAHMean
open Set Filter WP.External WP.Critical WP.RandomGeometry WP.V5.Local WP.V5.RootRegularity
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.GlobalAllocation WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus
open WP.V5.Local.SphereFamily WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.LeadingLimit WP.V5.OriginalLeadingPattern

/-- The complete ACTUAL one-root source kernel, in original positive
physical edge coordinates, has the proved critical approximation. -/
theorem actual_pattern_dense_kernel_uniform {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
    (hd:Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop atTop)
    (W:ℝ)(hW:0 ≤ W):
    TendstoUniformlyOn
      (fun i (y:PositiveLengths (Fintype.card p.Edge))=>
        (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a)
          (gs i) (ns i) y.val/cuspVolume G (gs i) (ns i))/(ns i:ℝ))
      (fun y=>criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val)
      atTop (physicalBox (Fintype.card p.Edge) W) := by
  have hRoot:∀i∈({root p}:Finset _),WP.Stable h ((skeleton p).degree i+a):=by
    intro i hi
    have hh:i=root p:=Finset.mem_singleton.mp hi
    subst i
    simpa only [source_root_degree,Nat.add_comm] using st
  have hCover:∀e:Fin (Fintype.card p.Edge),
      (skeleton p).edgeVertex (e,0)∈({root p}:Finset _) ∨
        (skeleton p).edgeVertex (e,1)∈({root p}:Finset _):=by
    intro e
    obtain ⟨b,hb⟩:=skeleton_star p e
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
  have ht:=WP.V5.DenseTwoCarrier.actual_complete_dense_uniform P G (skeleton p)
    (skeleton_connected p) {root p} (Or.inl (Finset.card_singleton _)) hCover
    (fun _=>h) (fun _=>a) hRoot gs ns hg hd W hW
  simp only [Finset.card_singleton,pow_one] at ht
  exact (ht.comp Subtype.val).mono (fun y hy e=>⟨(y.property e).le,hy e⟩)

/-- The existing deterministic density-family critical limit, in original
positive physical coordinates. It is used only for the critical kernel's
Borel/boundedness and printed-density identification, not to replace the
actual surface dense limit above. -/
theorem actual_pattern_model_infinity_uniform {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(W:ℝ)(hW:0 ≤ W):
    TendstoUniformlyOn (fun (lam:ℝ)(y:PositiveLengths (Fintype.card p.Edge))=>
      fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val)
      (fun y=>criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val)
      atTop (physicalBox (Fintype.card p.Edge) W) := by
  have hRoot:∀i∈({root p}:Finset _),WP.Stable h ((skeleton p).degree i+a):=by
    intro i hi
    have hh:i=root p:=Finset.mem_singleton.mp hi
    subst i
    simpa only [source_root_degree,Nat.add_comm] using st
  have ht:=actual_model_infinity_uniform P G (skeleton p) (skeleton_connected p)
    {root p} (Finset.singleton_nonempty _) (fun _=>h) (fun _=>a) hRoot W hW
  exact (ht.comp Subtype.val).mono (fun y hy e=>⟨(y.property e).le,hy e⟩)

/-- Joint physical measurability of the literal critical kernel, for the
same generic G as the actual endpoint theorem. -/
theorem measurable_actual_critical_pattern_model {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k)):
    Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
      criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val) := by
  have hTop:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=
    tendsto_atTop_mono (fun m=>by linarith) tendsto_natCast_atTop_atTop
  apply measurable_of_tendsto_metrizable
    (fun m=>measurable_original_fixedModel (G:=G) p h a st (fun n=>n)
      (fun n=>Nat.floor (((m:ℝ)+1)*(n:ℝ))) tendsto_id ((m:ℝ)+1) (by positivity)
      (by simpa only [Function.comp_def] using
        (tendsto_nat_floor_mul_div_atTop (show 0 ≤ (m:ℝ)+1 by positivity)).comp tendsto_natCast_atTop_atTop))
  apply tendsto_pi_nhds.mpr
  intro y
  let W:ℝ:=∑e,y.val e
  have hW:0 ≤ W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
  have hy:y∈physicalBox (Fintype.card p.Edge) W:=by
    intro e
    exact Finset.single_le_sum (fun i _=>(y.property i).le) (Finset.mem_univ e)
  simpa only [Function.comp_def] using
    ((actual_pattern_model_infinity_uniform (G:=G) p h a st W hW).tendsto_at hy).comp hTop

/-- Honest whole-box bound on the same critical kernel; no supplied
supremum or endpoint estimate is a premise. -/
theorem bounded_actual_critical_pattern_model {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(W:ℝ)(hW:0 ≤ W):
    ∃C:ℝ,0 ≤ C ∧∀y:PositiveLengths (Fintype.card p.Edge),y∈physicalBox (Fintype.card p.Edge) W →
      |criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val| ≤ C := by
  have hu:=actual_pattern_model_infinity_uniform (G:=G) p h a st W hW
  obtain ⟨lam,hlam,hclose⟩:=((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one)).exists
  obtain ⟨C,hC,hBound⟩:=bounded_original_fixedModel (G:=G) p h a st (fun m=>m)
    (fun m=>Nat.floor (lam*(m:ℝ))) tendsto_id lam hlam
    (by simpa only [Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop) W hW
  refine ⟨C+1,by linarith,?_⟩
  intro y hy
  have hh:|criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val-
      fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val| ≤ 1:=by
    simpa only [Real.dist_eq] using (hclose y hy).le
  have hb:=hBound y hy
  have ha:|criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val| ≤
      |criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val-
        fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val|+
      |fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val| := by
    calc
      _=|((criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val-
        fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val)+
        fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val)|:=by congr 1;ring
      _ ≤ _:=abs_add_le _ _
  linarith

end WP.V5.DenseAHMean

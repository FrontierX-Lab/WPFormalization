import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.AllGenus
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Bound
import Papers.WP.Proof.Local.NonsimplePatternMean.Kernel
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v w
namespace WP.V5.FixedAHMean
open Set Filter WP.External WP.Critical WP.RandomGeometry WP.V5.Local WP.V5.RootRegularity
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.GlobalAllocation WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus
open WP.V5.Local.SphereFamily WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.LeadingLimit WP.V5.OriginalLeadingPattern

/-- The complete ACTUAL one-root source kernel, in original positive
physical edge coordinates, has the proved critical approximation at EVERY fixed genus, including zero. -/
theorem actual_pattern_fixed_genus_kernel_uniform {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
    (g:ℕ)
    (W:ℝ)(hW:0 ≤ W):
    TendstoUniformlyOn
      (fun i (y:PositiveLengths (Fintype.card p.Edge))=>
        (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a)
          g i y.val/cuspVolume G g i)/(i:ℝ))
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
  have ht:=WP.V5.SpherePhysical.actual_complete_kernel_all_fixed_genus_uniform P G (skeleton p)
    (skeleton_connected p) {root p} (Or.inl (Finset.card_singleton _))
    (fun _=>h) (fun _=>a) hRoot hCover g W hW
  simp only [Finset.card_singleton,pow_one] at ht
  exact (ht.comp Subtype.val).mono (fun y hy e=>⟨(y.property e).le,hy e⟩)

/-- Physical critical-kernel measurability from actual sphere kernels,
without a finite-density or genus-growth substitution. -/
theorem measurable_actual_critical_pattern_model {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k)):
    Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
      criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val) := by
  apply measurable_of_tendsto_metrizable
    (fun n=>(measurable_jointKernel (skeleton p) {root p} (fun _=>h) (fun _=>a) 0 n).div_const _ |>.div_const _)
  apply tendsto_pi_nhds.mpr
  intro y
  let W:ℝ:=∑e,y.val e
  have hW:0≤W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
  have hy:y∈physicalBox (Fintype.card p.Edge) W:=by
    intro e
    exact Finset.single_le_sum (fun i _=>(y.property i).le) (Finset.mem_univ e)
  exact (actual_pattern_fixed_genus_kernel_uniform (G:=G) p h a st 0 W hW).tendsto_at hy

/-- Honest compact-box critical bound, using one finite sphere kernel. -/
theorem bounded_actual_critical_pattern_model {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))(W:ℝ)(hW:0≤W):
    ∃C:ℝ,0≤C ∧∀y:PositiveLengths (Fintype.card p.Edge),y∈physicalBox (Fintype.card p.Edge) W →
      |criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val|≤C := by
  have hu:=actual_pattern_fixed_genus_kernel_uniform (G:=G) p h a st 0 W hW
  obtain ⟨n,hn⟩:=(Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one).exists
  obtain ⟨C,hC,hBound⟩:=bounded_jointKernel_on_box (G:=G) (skeleton p) {root p}
    (fun _=>h) (fun _=>a) 0 n W
  refine ⟨C+1,by linarith,?_⟩
  intro y hy
  have hh:|criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val-
    (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) 0 n y.val/cuspVolume G 0 n)/(n:ℝ)|≤1:=by
    simpa only [Real.dist_eq] using (hn y hy).le
  have hb:=hBound y hy
  calc
    _≤|criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val-
      (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) 0 n y.val/cuspVolume G 0 n)/(n:ℝ)|+
      |(jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) 0 n y.val/cuspVolume G 0 n)/(n:ℝ)|:=by
      simpa only [sub_add_cancel] using abs_add_le
        (criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val-
          (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) 0 n y.val/cuspVolume G 0 n)/(n:ℝ))
        ((jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) 0 n y.val/cuspVolume G 0 n)/(n:ℝ))
    _≤C+1:=by linarith

end WP.V5.FixedAHMean

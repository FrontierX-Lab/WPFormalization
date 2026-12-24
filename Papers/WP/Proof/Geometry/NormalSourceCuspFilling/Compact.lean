import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Labels
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualDepthDisks

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SourceCuspFilling
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Task2.CriticalMoving Set
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- The actual complete labelled class dictionary supplies FINITENESS;
no numeric cusp count is substituted for the original end classes. -/
@[instance_reducible]
noncomputable def sourceCuspFintype:Fintype (ParabolicCuspClass C.lift.group):=
  Fintype.ofEquiv (Fin C.atlas.count) (sourceCuspEquiv C)

/-- The old actual compact core and ALL original closed tails cover the
SOLE already constructed filling, not a second compactified carrier. -/
theorem source_full_finite_completion (e:ℝ) (he:0<e) (hes:e<fillCut):
    let _ :=sourceCuspFintype C
    filledCompletion C.lift.group (uniformCore C e he) Finset.univ (cuspDiskRadius e)
      (cuspDiskRadius_strictMono he hes)=univ:=by
  dsimp only
  let :=sourceCuspFintype C
  rw [filledCompletion_eq_actual_closed_tails C.lift.group (uniformCore C e he) Finset.univ e he hes]
  apply Set.eq_univ_iff_forall.mpr
  intro p
  cases p with
  | inl x=>
    by_cases hx:x∈uniformCore C e he
    · exact Or.inl ⟨x,hx,rfl⟩
    · have hxt:x∈⋃j:Fin C.atlas.count,range (uniformTail C j e he):=by
        by_contra hn
        exact hx hn
      obtain ⟨j,hj⟩:=mem_iUnion.mp hxt
      have ht:x∈cuspRegion C.lift.group e (C.atlas.generator j):=by
        simpa only [uniform_tail_range] using hj
      have hc:x∈closure (cuspClassRegionAt C.lift.group e (sourceCuspEquiv C j)):=by
        rw [sourceCuspEquiv_region]
        exact subset_closure ht
      exact Or.inr (mem_iUnion.mpr ⟨sourceCuspEquiv C j,
        mem_iUnion.mpr ⟨Finset.mem_univ _,Or.inl ⟨x,hc,rfl⟩⟩⟩)
  | inr c=>
    exact Or.inr (mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨Finset.mem_univ _,Or.inr rfl⟩⟩)

/-- Normal SAME-source finite-area cusp geometry genuinely makes the
ORIGINAL sole filling compact. Its existing topology/omega/T2/connected
proofs are reused unchanged; no wanted filled-surface field is assumed. -/
theorem normal_source_filling_compact:CompactSpace (FilledPoint C.lift.group):=by
  let :=sourceCuspFintype C
  have he:0<(1/16:ℝ):=by norm_num
  have hes:(1/16:ℝ)<fillCut:=by norm_num
  have hc:=filledCompletion_compact C.lift.group (uniformCore C (1/16) he) Finset.univ
    (cuspDiskRadius (1/16)) (cuspDiskRadius_strictMono he hes)
      (uniform_core_compact C (1/16) he)
  rw [source_full_finite_completion C (1/16) he hes] at hc
  exact isCompact_univ_iff.mp hc

end WP.V5.Spectral.SourceCuspFilling

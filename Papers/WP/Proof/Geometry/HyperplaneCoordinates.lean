import Papers.WP.Proof.Geometry.HyperplaneTransitions

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal Bundle Set Topology
open scoped Manifold ContDiff
attribute [local instance] Classical.propDecidable

instance tautologicalTrivialization_memAtlas (i : Bool) :
    MemTrivializationAtlas (tautologicalTrivialization i) := ⟨⟨i,rfl⟩⟩

instance constantTrivialization_memAtlas :
    MemTrivializationAtlas (Bundle.Trivial.trivialization PLine ℂ) := ⟨rfl⟩

/-- The actual Hom-bundle chart, before identifying End(C) with C by evaluation at one. -/
def hyperplaneTrivialization (i : Bool) :
    Trivialization (ℂ →L[ℂ] ℂ) (TotalSpace.proj : HyperplaneTotal → PLine) :=
  (tautologicalTrivialization i).continuousLinearMap (RingHom.id ℂ)
    (Bundle.Trivial.trivialization PLine ℂ)

@[simp] theorem hyperplaneTrivialization_baseSet (i : Bool) :
    (hyperplaneTrivialization i).baseSet=(lineChart i).source := by
  simp only [hyperplaneTrivialization,Trivialization.baseSet_continuousLinearMap]
  exact inter_univ _

def hyperplaneChartCoefficient (i : Bool) (q : HyperplaneTotal) : ℂ :=
  ((hyperplaneTrivialization i) q).2 1

theorem hyperplaneChartCoefficient_eq (i : Bool) (q : HyperplaneTotal)
    (hq : q.proj∈(lineChart i).source) :
    hyperplaneChartCoefficient i q=hyperplaneFiberEquiv i q.proj hq q.snd := by
  unfold hyperplaneChartCoefficient hyperplaneTrivialization
  rw [Trivialization.continuousLinearMap_apply]
  simp only [Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  rw [Trivialization.symmL_apply _ hq,Trivialization.symm_apply _ hq]
  change q.snd (if h : q.proj∈(lineChart i).source then
    (fiberEquiv i q.proj h).symm 1 else 0)=_
  rw [dite_eq_left hq,hyperplaneFiberEquiv_apply]

theorem hyperplaneChartCoefficient_continuousOn (i : Bool) :
    ContinuousOn (hyperplaneChartCoefficient i) {q : HyperplaneTotal | q.proj∈(lineChart i).source} := by
  have h := (hyperplaneTrivialization i).continuousOn.snd.clm_apply
    (continuousOn_const : ContinuousOn (fun _ : HyperplaneTotal => (1:ℂ)) _)
  exact h.mono (fun q hq => by
    change q.proj∈(hyperplaneTrivialization i).baseSet
    simpa only [hyperplaneTrivialization_baseSet,Set.mem_ofPred_eq] using hq)

instance hyperplaneTrivialization_memAtlas (i : Bool) :
    MemTrivializationAtlas (hyperplaneTrivialization i) := by
  unfold hyperplaneTrivialization
  infer_instance

theorem hyperplaneChartCoefficient_analyticOn (i : Bool) :
    ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) 𝓘(ℂ) ω
      (hyperplaneChartCoefficient i) {q : HyperplaneTotal | q.proj∈(lineChart i).source} := by
  have hfull : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ))
      (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (hyperplaneTrivialization i)
      (hyperplaneTrivialization i).source :=
    (hyperplaneTrivialization i).contMDiffOn (IB:=𝓘(ℂ)) (n:=ω)
  have h : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun q : HyperplaneTotal => ((hyperplaneTrivialization i) q).2)
      (hyperplaneTrivialization i).source := fun q hq => (hfull q hq).snd
  exact (h.clm_apply contMDiffOn_const).mono (fun q hq => by
    change q.proj∈(hyperplaneTrivialization i).baseSet
    simpa only [hyperplaneTrivialization_baseSet,Set.mem_ofPred_eq] using hq)

end WP.Geometry.ProjectiveLineBundle

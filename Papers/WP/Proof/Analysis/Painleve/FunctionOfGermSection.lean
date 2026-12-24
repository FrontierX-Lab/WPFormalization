import Papers.WP.Proof.Analysis.Painleve.GermCoordinates

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- A genuine germ section determines one actual total complex function by its
canonical values. Local section membership will prove this function meromorphic,
including the canonical pole values. -/
def sectionFunction (G : ℂ → SolutionGerm) (z : ℂ) : ℂ := value (G z)

theorem sectionFunction_local_representative (G : ℂ → SolutionGerm)
    (hcont : Continuous G) (hbase : ∀ z, (G z).point=z) (p : ℂ) :
    ∃ f : ℂ → ℂ, Valid f p ∧ G p∈sectionSet f Set.univ ∧ f =ᶠ[𝓝 p] sectionFunction G := by
  obtain ⟨f,r,hr,hvalid,hevent⟩ := continuousAt_eventually_section (hcont.continuousAt (x := p))
  have hcenter := hevent.self_of_nhds
  have hv : Valid f p := by
    have h := hvalid (G p).point (Metric.mem_ball_self hr)
    rwa [hbase] at h
  refine ⟨f,hv,sectionSet_mono f (subset_univ _) hcenter,?_⟩
  filter_upwards [hevent] with z hz
  dsimp only [sectionFunction]
  rw [value_eq_of_mem hz,hbase]

theorem sectionFunction_valid (G : ℂ → SolutionGerm)
    (hcont : Continuous G) (hbase : ∀ z, (G z).point=z) (p : ℂ) : Valid (sectionFunction G) p := by
  obtain ⟨f,hf,_hmem,he⟩ := sectionFunction_local_representative G hcont hbase p
  exact (valid_congr he).mp hf

/-- The full actual function germ agrees with the original section, even at
poles; this is stronger than merely recovering the same finite value. -/
theorem sectionFunction_mem (G : ℂ → SolutionGerm)
    (hcont : Continuous G) (hbase : ∀ z, (G z).point=z) (p : ℂ) :
    G p∈sectionSet (sectionFunction G) Set.univ := by
  obtain ⟨f,_hf,hmem,he⟩ := sectionFunction_local_representative G hcont hbase p
  refine ⟨mem_univ _,hmem.2.trans (Filter.Germ.coe_eq.mpr ?_)⟩
  rwa [hbase]

theorem sectionFunction_germ (G : ℂ → SolutionGerm)
    (hcont : Continuous G) (hbase : ∀ z, (G z).point=z) (p : ℂ) :
    ofFunction (sectionFunction G) p (sectionFunction_valid G hcont hbase p)=G p := by
  apply point_injOn_sectionSet (sectionFunction G) Set.univ
    (ofFunction_mem_sectionSet (sectionFunction_valid G hcont hbase p) (mem_univ p))
    (sectionFunction_mem G hcont hbase p)
  exact (hbase p).symm

theorem sectionFunction_analytic_iff (G : ℂ → SolutionGerm)
    (hcont : Continuous G) (hbase : ∀ z, (G z).point=z) (p : ℂ) :
    AnalyticAt ℂ (sectionFunction G) p ↔ Regular (G p) := by
  have h := (regular_iff_of_mem (sectionFunction_mem G hcont hbase p)).symm
  rwa [hbase] at h

theorem sectionFunction_deriv (G : ℂ → SolutionGerm)
    (hcont : Continuous G) (hbase : ∀ z, (G z).point=z) (p : ℂ) :
    deriv (sectionFunction G) p=slope (G p) := by
  have h := (slope_eq_of_mem (sectionFunction_mem G hcont hbase p)).symm
  rwa [hbase] at h

end WP.Analysis.PainleveGerms.SolutionGerm

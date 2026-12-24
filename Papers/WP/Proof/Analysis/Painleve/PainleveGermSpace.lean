import Papers.WP.Proof.Analysis.Painleve.PainleveGermLocality

noncomputable section
namespace WP.Analysis.PainleveGerms
open Set Filter
open scoped Topology

/-- Points of the actual continuation space are full function germs of genuine
canonical meromorphic PI solutions, together with their actual base point. -/
structure SolutionGerm where
  point : ℂ
  functionGerm : Filter.Germ (𝓝 point) ℂ
  validRepresentative : ∃ f : ℂ → ℂ, Valid f point ∧ (f : Filter.Germ (𝓝 point) ℂ) = functionGerm

namespace SolutionGerm

/-- The actual germ of a concrete local PI function. -/
def ofFunction (f : ℂ → ℂ) (p : ℂ) (hf : Valid f p) : SolutionGerm :=
  ⟨p,f,⟨f,hf,rfl⟩⟩

@[simp] theorem ofFunction_point (f : ℂ → ℂ) (p : ℂ) (hf : Valid f p) :
    (ofFunction f p hf).point = p := rfl

@[simp] theorem ofFunction_germ (f : ℂ → ℂ) (p : ℂ) (hf : Valid f p) :
    (ofFunction f p hf).functionGerm = (f : Filter.Germ (𝓝 p) ℂ) := rfl

/-- Representatives determine the same point exactly when their true germs agree. -/
theorem ofFunction_eq_iff {f g : ℂ → ℂ} {p : ℂ} (hf : Valid f p) (hg : Valid g p) :
    ofFunction f p hf = ofFunction g p hg ↔ f =ᶠ[𝓝 p] g := by
  constructor
  · intro h
    have he : HEq (ofFunction f p hf).functionGerm (ofFunction g p hg).functionGerm := by
      rw [h]
    exact Filter.Germ.coe_eq.mp (eq_of_heq he)
  · intro h
    have he := Filter.Germ.coe_eq.mpr h
    dsimp [ofFunction]
    congr 1

/-- The section of actual PI germs induced by a fixed function on a set. -/
def sectionSet (f : ℂ → ℂ) (U : Set ℂ) : Set SolutionGerm :=
  {g | g.point ∈ U ∧ g.functionGerm = (f : Filter.Germ (𝓝 g.point) ℂ)}

theorem sectionSet_mono (f : ℂ → ℂ) {U V : Set ℂ} (h : U ⊆ V) :
    sectionSet f U ⊆ sectionSet f V := fun _ hg => ⟨h hg.1,hg.2⟩

theorem ofFunction_mem_sectionSet {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hf : Valid f p) (hp : p ∈ U) : ofFunction f p hf ∈ sectionSet f U := ⟨hp,rfl⟩

theorem point_injOn_sectionSet (f : ℂ → ℂ) (U : Set ℂ) :
    InjOn point (sectionSet f U) := by
  rintro ⟨p,a,ha⟩ h₁ ⟨q,b,hb⟩ h₂ hp
  change p=q at hp
  subst q
  have he : a=b := h₁.2.trans h₂.2.symm
  cases he
  rfl

/-- Each point admits an actual representative on a positive-radius valid disk. -/
theorem exists_section_ball (g : SolutionGerm) :
    ∃ (f : ℂ → ℂ) (r : ℝ), 0 < r ∧
      (∀ z ∈ Metric.ball g.point r, Valid f z) ∧ g ∈ sectionSet f (Metric.ball g.point r) := by
  obtain ⟨f,hf,hfg⟩ := g.validRepresentative
  obtain ⟨r,hr,hball⟩ := exists_valid_ball hf
  exact ⟨f,r,hr,hball,Metric.mem_ball_self hr,hfg.symm⟩

/-- No formal solution is being identified with an arbitrary representative:
section membership recovers actual validity at the base point. -/
theorem valid_of_mem_sectionSet {g : SolutionGerm} {f : ℂ → ℂ} {U : Set ℂ}
    (hg : g ∈ sectionSet f U) : Valid f g.point := by
  obtain ⟨h,hh,he⟩ := g.validRepresentative
  exact (valid_congr (Filter.Germ.coe_eq.mp (he.trans hg.2))).mp hh

end SolutionGerm
end WP.Analysis.PainleveGerms

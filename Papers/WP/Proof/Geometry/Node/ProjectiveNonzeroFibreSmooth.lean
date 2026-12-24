import Papers.WP.Proof.Geometry.Node.ProjectiveScalarInfinityFibres

/-! Smoothness of the actual categorical nonzero projective fibres follows
from their three true base-changed charts. No point-set fibre is substituted. -/
noncomputable section
namespace WP.Geometry.ProjectiveScalarFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
open scoped WP.Geometry.ProjectiveScalarFibre
variable (K : Type*) [Field K] (c : K)

def chartModel : Fin 3 → Scheme := ![InfinityChart K c false, InfinityChart K c true, ZChart K c]
def chartMap : (i : Fin 3) → chartModel K c i ⟶ Fibre K c :=
  Fin.cases (infinityToFibre K c false)
    (Fin.cases (infinityToFibre K c true) (Fin.cases (zToFibre K c) (fun i => False.elim (Nat.not_lt_zero _ i.isLt))))

scoped instance chartMap_open (i : Fin 3) : IsOpenImmersion (chartMap K c i) := by
  fin_cases i
  · change IsOpenImmersion (infinityToFibre K c false)
    infer_instance
  · change IsOpenImmersion (infinityToFibre K c true)
    infer_instance
  · change IsOpenImmersion (pullback.fst (toTotal K c) (ProjectiveZeroFiber.familyZEmbedding K))
    infer_instance
open scoped WP.Geometry.ProjectiveScalarFibre

def chartOpen (i : Fin 3) : (Fibre K c).Opens :=
  toTotal K c ⁻¹ᵁ ProjectiveSmoothing.standardChart K i

theorem chartMap_range (i : Fin 3) : (chartMap K c i).opensRange = chartOpen K c i := by
  fin_cases i
  · exact infinityToFibre_range K c false
  · exact infinityToFibre_range K c true
  · change (pullback.fst (toTotal K c) (ProjectiveZeroFiber.familyZEmbedding K)).opensRange = _
    rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyZEmbedding_range]
    rfl

theorem chartOpens_cover : ⨆ i : Fin 3, chartOpen K c i = ⊤ :=
  Scheme.Hom.iSup_preimage_eq_top _ (ProjectiveSmoothing.standardCharts_cover K)

def chartCover : (Fibre K c).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 3) (chartModel K c) (chartMap K c) (by
    intro x
    have hx : x ∈ ⨆ i : Fin 3, chartOpen K c i := by rw [chartOpens_cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    rw [← chartMap_range] at hi
    change ∃ y, chartMap K c i y = x at hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨i, y, hy⟩) (by intro i; infer_instance)

theorem structureMorphism_smooth (hc : c ≠ 0) : Smooth (structureMorphism K c) := by
  let : IsZariskiLocalAtSource (@Smooth) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (f := structureMorphism K c) (𝒰 := chartCover K c)).mpr
  intro i
  change Fin 3 at i
  change Smooth (chartMap K c i ≫ structureMorphism K c)
  fin_cases i
  · exact infinityChart_smooth K c false
  · exact infinityChart_smooth K c true
  · exact zChart_smooth K c hc

theorem structureMorphism_proper : IsProper (structureMorphism K c) := by
  let : IsProper (ProjectiveSmoothing.structureMorphism K) :=
    ProjectiveSmoothing.structureMorphism_proper K
  change IsProper (pullback.snd (ProjectiveSmoothing.structureMorphism K) (scalarPoint K c))
  infer_instance

theorem structureMorphism_flat : Flat (structureMorphism K c) := by
  let : Flat (ProjectiveSmoothing.structureMorphism K) :=
    ProjectiveSmoothing.structureMorphism_flat K
  change Flat (pullback.snd (ProjectiveSmoothing.structureMorphism K) (scalarPoint K c))
  infer_instance

theorem complexNonzeroFibre_smooth (c : ℂ) (hc : c ≠ 0) :
    Smooth (structureMorphism ℂ c) := structureMorphism_smooth ℂ c hc

theorem complexFibre_proper (c : ℂ) : IsProper (structureMorphism ℂ c) :=
  structureMorphism_proper ℂ c

end WP.Geometry.ProjectiveScalarFibre

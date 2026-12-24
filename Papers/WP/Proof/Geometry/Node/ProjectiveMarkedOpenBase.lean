import Papers.WP.Proof.Geometry.Node.ProjectiveSectionChartPreimages

/-! The true D(T−1) base and literal pullback of the fixed family;
all four marks are the canonical base changes of the original sections. -/
noncomputable section
namespace WP.Geometry.ProjectiveMarkedSmoothing
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveSmoothingSections
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K]

def baseOpen : (Spec (CommRingCat.of (Polynomial K))).Opens :=
  PrimeSpectrum.basicOpen (X - 1 : Polynomial K)
abbrev OpenBase := (baseOpen K).toScheme
def baseEmbedding : OpenBase K ⟶ Spec (CommRingCat.of (Polynomial K)) := (baseOpen K).ι
abbrev Family := pullback (ProjectiveSmoothing.structureMorphism K) (baseEmbedding K)
def toTotal : Family K ⟶ ProjectiveSmoothing.totalScheme K := pullback.fst _ _
def structureMorphism : Family K ⟶ OpenBase K := pullback.snd _ _

@[reassoc] theorem base_square : toTotal K ≫ ProjectiveSmoothing.structureMorphism K =
    structureMorphism K ≫ baseEmbedding K := pullback.condition

def mark (i : Fin 4) : OpenBase K ⟶ Family K :=
  pullback.lift (baseEmbedding K ≫ fourSections K i) (𝟙 _) (by
    rw [Category.assoc, fourSections_base, Category.comp_id, Category.id_comp])

@[reassoc] theorem mark_fst (i : Fin 4) : mark K i ≫ toTotal K =
    baseEmbedding K ≫ fourSections K i := pullback.lift_fst _ _ _

@[reassoc] theorem mark_snd (i : Fin 4) : mark K i ≫ structureMorphism K = 𝟙 _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem mark_base (i : Fin 4) : mark K i ≫ toTotal K ≫
    ProjectiveSmoothing.structureMorphism K = baseEmbedding K := by
  rw [mark_fst_assoc, fourSections_base, Category.comp_id]

@[reassoc] theorem mark_ground (i : Fin 4) : mark K i ≫ toTotal K ≫
    ProjectiveSmoothing.groundMorphism K =
      baseEmbedding K ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  rw [mark_fst_assoc, fourSections_ground]

theorem structureMorphism_proper : IsProper (structureMorphism K) := by
  let : IsProper (ProjectiveSmoothing.structureMorphism K) :=
    ProjectiveSmoothing.structureMorphism_proper K
  change IsProper (pullback.snd _ _)
  infer_instance

theorem structureMorphism_flat : Flat (structureMorphism K) := by
  let : Flat (ProjectiveSmoothing.structureMorphism K) := ProjectiveSmoothing.structureMorphism_flat K
  change Flat (pullback.snd _ _)
  infer_instance

end WP.Geometry.ProjectiveMarkedSmoothing

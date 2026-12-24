import Papers.WP.Proof.Local.RootedCutCover.Components
import Papers.WP.Proof.Critical.CutSkeletonDegree

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.RootedCutCover
open WP.External WP.Critical

/-- Finite NORMAL source combinatorial data, independent of g,n. It contains
only a bounded vertex count, actual ordered edge incidences, a named root,
and bounded root genus/cusp counts. No geometry/statistic/result fields. -/
abbrev RootTemplate (r M : ℕ) :=
  Σ q : Fin (M+4), (Fin r×Fin 2→Fin q.val) × Fin q.val × Fin (M+3) × Fin (M+3)

namespace RootTemplate
variable {r M : ℕ}
def vertices (t : RootTemplate r M) : ℕ := t.1.val
def skeleton (t : RootTemplate r M) : CutSkeleton r t.vertices := ⟨t.2.1⟩
def root (t : RootTemplate r M) : Fin t.vertices := t.2.2.1
def genus (t : RootTemplate r M) : ℕ := t.2.2.2.1.val
def cuspCount (t : RootTemplate r M) : ℕ := t.2.2.2.2.val

/-- Only the ROOT values are fixed by the later orbit filter. These zeros
outside the root do not declare the exterior genera/cusps to be zero. -/
def genera (t : RootTemplate r M) : Fin t.vertices→ℕ :=
  fun i => if i=t.root then t.genus else 0

def cuspCounts (t : RootTemplate r M) : Fin t.vertices→ℕ :=
  fun i => if i=t.root then t.cuspCount else 0

/-- Original finite source conditions, not an estimate or asymptotic field. -/
def Valid (t : RootTemplate r M) : Prop :=
  t.skeleton.Connected ∧
  (∀e : Fin r,t.skeleton.edgeVertex (e,0)=t.root ∨ t.skeleton.edgeVertex (e,1)=t.root) ∧
  WP.Stable t.genus (t.skeleton.degree t.root+t.cuspCount) ∧
  2*t.genus+(t.skeleton.degree t.root+t.cuspCount)≤M+2

@[simp] theorem genera_root (t : RootTemplate r M) : t.genera t.root=t.genus := by
  simp [genera]

@[simp] theorem cuspCounts_root (t : RootTemplate r M) : t.cuspCounts t.root=t.cuspCount := by
  simp [cuspCounts]

end RootTemplate

/-- The list ranges over every normal bounded skeleton/root template.
Its finiteness comes from finite incidence maps; no genus/cusp poolcard. -/
def validTemplates (r M : ℕ) : Finset (RootTemplate r M) := by
  classical
  exact Finset.univ.filter RootTemplate.Valid

@[simp] theorem mem_validTemplates {r M : ℕ} (t : RootTemplate r M) :
    t∈validTemplates r M ↔ t.Valid := by
  classical
  simp only [validTemplates,Finset.mem_filter,Finset.mem_univ,true_and]

end WP.V5.Stage1.RootedCutCover

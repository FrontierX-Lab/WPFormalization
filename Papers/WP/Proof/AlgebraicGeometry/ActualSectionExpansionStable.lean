import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionFinite

/-! Stable expansion with all original sections followed by the additional mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)
variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected
attribute [local instance] originalNoeth originalSeparated


variable (hd : ∀ i, Disjoint (Set.range (D.F.marks i)) (Set.range D.point))

def oldLabel (i : Fin n) : S ⟶ D.src := (D.old_lift i (hd i)).choose

def labels : Fin (n + 1) → (S ⟶ D.src) := Fin.snoc (D.oldLabel hd) D.mark

theorem last : D.labels hd (Fin.last n) = D.mark := Fin.snoc_last _ _

theorem prev (i : Fin n) : D.labels hd i.castSucc = D.oldLabel hd i := Fin.snoc_castSucc _ _ _

theorem prev_down (i : Fin n) : D.labels hd i.castSucc ≫ D.down = D.F.marks i := by
  rw [D.prev]; exact (D.old_lift i (hd i)).choose_spec.1

theorem disjoint : Pairwise fun i j =>
    Disjoint (Set.range (D.labels hd i)) (Set.range (D.labels hd j)) := by
  intro i j h
  suffices Disjoint (Set.range (D.labels hd i ≫ D.down))
      (Set.range (D.labels hd j ≫ D.down)) by
    rw [Set.disjoint_left] at this ⊢
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact this ⟨x, rfl⟩ ⟨y, congrArg D.down hy⟩
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (h rfl).elim
  · rw [D.last, D.contracts, D.prev_down]
    exact (hd _).symm
  · rw [D.prev_down, D.last, D.contracts]
    exact hd _
  · rw [D.prev_down, D.prev_down]
    exact D.F.disjoint (fun e => h (congrArg Fin.castSucc e))

def family : PointedPrestableFamily S g (n + 1) where
  curve := D.src
  projection := D.projection
  proper := D.proper
  flat := D.flat
  lfp := D.lfp
  connected := D.connected
  reduced := D.reduced
  geometricFibres _ _ t := D.fibre t
  marks := D.labels hd
  disjoint := D.disjoint hd
  section_eq i := by
    induction i using Fin.lastCases
    · rw [D.last, D.mark_section]
    · change _ ≫ D.down ≫ D.F.projection = _
      rw [← Category.assoc, D.prev_down, D.F.section_eq]
  smoothMarks i := Classical.choice (by
    induction i using Fin.lastCases
    · rw [D.last]; exact ⟨D.smooth⟩
    · rw [D.prev]; exact (D.old_lift _ (hd _)).choose_spec.2)

theorem stable (hD : HasFiniteGeometricAutomorphisms D.F) :
    HasFiniteGeometricAutomorphisms (D.family hd) := by
  intro K _ _ t
  apply D.finite_automorphisms t hD (fibreMarks (D.family hd) t)
  · intro i
    apply pullback.hom_ext
    · rw [Category.assoc, actualContractionBaseChange_fst, ← Category.assoc]
      have h₁ : fibreMarks (D.family hd) t i.castSucc ≫ pullback.fst D.projection t =
          t ≫ D.labels hd i.castSucc := pullback.lift_fst _ _ _
      rw [show fibreMarks (D.family hd) t i.castSucc ≫ pullback.fst (D.down ≫ D.F.projection) t =
        t ≫ D.labels hd i.castSucc from h₁, Category.assoc]
      unfold fibreMarks
      rw [pullback.lift_fst]
      exact congrArg (t ≫ ·) (D.prev_down hd i)
    · rw [Category.assoc, actualContractionBaseChange_snd]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  · apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans
        ((congrArg (t ≫ ·) (D.last hd)).trans (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

def result (hD : HasFiniteGeometricAutomorphisms D.F) : StableMarkedCurveFamily S g (n + 1) :=
  ⟨D.family hd, D.stable hd hD⟩

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves

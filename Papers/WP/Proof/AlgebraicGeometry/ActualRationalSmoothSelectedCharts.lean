import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension

/-! Smooth quasi-compact parameters for all four-label open charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable TopologicalSpace
open WP.Geometry.ProjectiveLineRigidity WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

open SelectedChart NodalFreshMark

theorem parameter_compact (A : Model n) [CompactSpace A.base] :
    CompactSpace (parameter A.family) := by
  let : IsProper A.family.prestable.projection := A.family.prestable.proper
  let : CompactSpace A.family.prestable.curve :=
    QuasiCompact.compactSpace_of_compactSpace A.family.prestable.projection
  let : IsLocallyNoetherian A.family.prestable.curve :=
    LocallyOfFiniteType.isLocallyNoetherian A.family.prestable.projection
  let : AlgebraicGeometry.IsNoetherian A.family.prestable.curve := ⟨⟩
  let V : Set A.family.prestable.curve := (parameterOpen A.family).carrier
  have hc : IsCompact V := NoetherianSpace.isCompact V
  exact isCompact_iff_compactSpace.mp hc

theorem smooth_single (hn : 4 ≤ n) :
    ∃ Y : Model n, Single (Fin.castLEEmb hn) Y ∧ CompactSpace Y.base ∧
      SmoothOfRelativeDimension (n - 3) Y.ground := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : IsProper (lineStructureMorphism ℂ) := lineStructure_proper ℂ
    exact ⟨fourModel, projective_single,
      QuasiCompact.compactSpace_of_compactSpace (lineStructureMorphism ℂ),
      originalProjectiveLine_smoothOfRelativeDimensionOne ℂ⟩
  | succ m hm ih =>
    obtain ⟨Z, hz, hc, hd⟩ := ih
    refine ⟨extend Z, hz.succ, parameter_compact Z, ?_⟩
    have := parameter_dimension Z.family
    rw [show m + 1 - 3 = 1 + (m - 3) by omega]
    exact inferInstanceAs (SmoothOfRelativeDimension (1 + (m - 3)) (base Z.family ≫ Z.ground))

theorem smooth_chart (i : Fin 4 ↪ Fin n) :
    ∃ Y : Model n, Single i Y ∧ CompactSpace Y.base ∧
      SmoothOfRelativeDimension (n - 3) Y.ground := by
  have hn : 4 ≤ n := by simpa using Fintype.card_le_of_injective _ i.injective
  obtain ⟨Y, h, hc, hd⟩ := smooth_single hn
  obtain ⟨σ, e⟩ := exists_perm (Fin.castLEEmb hn) i
  exact ⟨_, h.relabel σ e, hc, hd⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing

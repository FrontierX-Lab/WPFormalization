import Papers.WP.Proof.AlgebraicGeometry.ActualValuedMarkedSplits

/-! Lift marked and crossing points under a closed modification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace Triples

variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Special (t : I → X) (Z : Set X) (x : X) : Prop :=
  x ∈ Z ∧ ((∃ i, t i = x) ∨ ∃ W ∈ irreducibleComponents X, W ≠ Z ∧ x ∈ W)

def Triple (t : I → X) (Z : Set X) : Prop :=
  ∃ a : Fin 3 → X, Function.Injective a ∧ ∀ i, Special t Z (a i)

def All (t : I → X) : Prop := ∀ Z ∈ irreducibleComponents X, Triple t Z

/-- Any point in a nontrivial fibre belongs to a component with three special points. -/
def Exceptional (f : Y → X) (w : I → Y) : Prop :=
  ∀ y z, f y = f z → y = z ∨ ∃ E ∈ irreducibleComponents Y, y ∈ E ∧ Triple w E

variable [QuasiSober X] [QuasiSober Y] {f : Y → X} {w : I → Y} {t : I → X}

omit [QuasiSober Y] in
/-- A component with a one-point fibre over the image of its generic point maps
onto a whole component. -/
theorem image_component (hc : Continuous f) (hcl : IsClosedMap f)
    (hs : Function.Surjective f) {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y)
    {y : Y} (hy : IsGenericPoint y Z) (hu : ∀ z, f y = f z → y = z) :
    f '' Z ∈ irreducibleComponents X := by
  obtain ⟨W, hW, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (hZ.1.image f hc.continuousOn)
  have hgen := hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents W hW)
  obtain ⟨z, hz⟩ := hs hW.1.genericPoint
  let T := irreducibleComponent z
  have hT : T ∈ irreducibleComponents Y := irreducibleComponent_mem_irreducibleComponents z
  have hST : W ⊆ f '' T := (hgen.mem_closed_set_iff
    (hcl _ (isClosed_irreducibleComponent (x := z)))).mp ⟨z, mem_irreducibleComponent, hz⟩
  obtain ⟨b, hb, hb'⟩ := hST (hsub ⟨y, hy.mem, rfl⟩)
  have hyt : y ∈ T := (hu b hb'.symm).symm ▸ hb
  have hZT := (hy.mem_closed_set_iff (isClosed_irreducibleComponent (x := z))).mp hyt
  have he : T = Z := Set.Subset.antisymm (hZ.2 hT.1 hZT) hZT
  rw [he] at hST
  exact (Set.Subset.antisymm hsub hST).symm ▸ hW

theorem lift (hc : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f)
    (hw : ∀ i, f (w i) = t i) (he : Exceptional f w) (ht : All t) : All w := by
  intro Z hZ
  by_cases h : Triple w Z
  · exact h
  have h₀ := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have h₁ (z : Y) (hz : f hZ.1.genericPoint = f z) : hZ.1.genericPoint = z := by
    rcases he _ _ hz with h' | ⟨E, hE, hg, htr⟩
    · exact h'
    have hsub := (h₀.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents E hE)).mp hg
    have hEZ : E = Z := Set.Subset.antisymm (hZ.2 hE.1 hsub) hsub
    exact (h (hEZ ▸ htr)).elim
  obtain ⟨a, ha, hspec⟩ := ht _ (image_component hc hcl hs hZ h₀ h₁)
  choose b hb hb' using fun i => (hspec i).1
  refine ⟨b, fun i j hij => ha ((hb' i).symm.trans ((congrArg f hij).trans (hb' j))), ?_⟩
  intro i
  refine ⟨hb i, ?_⟩
  by_cases hu : ∀ z, f (b i) = f z → b i = z
  · rcases (hspec i).2 with ⟨j, hj⟩ | ⟨W, hW, hne, hmem⟩
    · exact Or.inl ⟨j, (hu _ (by rw [hb', hw, hj])).symm⟩
    right
    have hgen := hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents W hW)
    obtain ⟨z, hz⟩ := hs hW.1.genericPoint
    let T := irreducibleComponent z
    have hT : T ∈ irreducibleComponents Y := irreducibleComponent_mem_irreducibleComponents z
    have hST : W ⊆ f '' T := (hgen.mem_closed_set_iff
      (hcl _ (isClosed_irreducibleComponent (x := z)))).mp ⟨z, mem_irreducibleComponent, hz⟩
    obtain ⟨y, hy, hy'⟩ := hST hmem
    refine ⟨T, hT, ?_, (hu y ((hb' i).trans hy'.symm)).symm ▸ hy⟩
    rintro rfl
    exact hne (Set.Subset.antisymm hST (hW.2 (hT.1.image f hc.continuousOn) hST))
  push Not at hu
  obtain ⟨z, hz, hn⟩ := hu
  obtain ⟨E, hE, hg, htr⟩ := (he _ _ hz).resolve_left hn
  exact Or.inr ⟨E, hE, fun e => h (e ▸ htr), hg⟩

end Triples

end WP.AlgebraicGeometry.MarkedCurves.SepTree

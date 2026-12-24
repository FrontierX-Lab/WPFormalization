import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusion

/-! The union of two independently chosen stable chart atlases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


abbrev both (Y : ι → Family g n) (Z : κ → Family g n) : ι ⊕ κ → Family g n :=
  Sum.elim Y Z

theorem atlas (h : StableMarkedFamilyOver.chartAtlas Y)
    (k : StableMarkedFamilyOver.chartAtlas Z) :
    StableMarkedFamilyOver.chartAtlas (both Y Z) := by
  intro X
  obtain ⟨V,C,hc,ec,hv⟩ := h X
  obtain ⟨W,D,hd,ed,_⟩ := k X
  refine ⟨Sum.elim V W, (fun i => by cases i with
    | inl i => exact C i
    | inr j => exact D j), ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hc i
    · exact hd j
  · rintro (i | j)
    · exact ec i
    · exact ed j
  intro x
  obtain ⟨i,t,ht⟩ := hv x
  exact ⟨.inl i, t, ht⟩

instance [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    (i : ι ⊕ κ) : LocallyOfFiniteType (both Y Z i).ground := by
  cases i with
  | inl i => exact inferInstanceAs (LocallyOfFiniteType (Y i).ground)
  | inr j => exact inferInstanceAs (LocallyOfFiniteType (Z j).ground)

def left (Z : κ → Family g n) (i : Index Y) : Index (both Y Z) := ⟨.inl i.1, i.2⟩

def right (Y : ι → Family g n) (j : Index Z) : Index (both Y Z) := ⟨.inr j.1, j.2⟩

def charts (P : Pieces Y d) (Q : Pieces Z d) : Pieces (both Y Z) d := by
  rintro ⟨i | j,s⟩
  · exact P ⟨i,s⟩
  · exact Q ⟨j,s⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

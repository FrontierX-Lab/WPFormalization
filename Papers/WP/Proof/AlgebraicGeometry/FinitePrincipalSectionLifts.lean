import Papers.WP.Proof.AlgebraicGeometry.TildeAdditiveSheafSections
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Data.Fintype.EquivFin

/-! # Actual finite principal local lifts of a sheaf epimorphism -/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace WP.AlgebraicGeometry.AffineH1

variable {R : CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- An actual epimorphism of additive sheaves admits actual local lifts of every global
section on a finite principal cover. No module structure or quasicoherence of the two
sheaves is required. The finite index is allowed to be empty. -/
theorem exists_finite_principal_lifts
    {I Q : TopCat.Sheaf AddCommGrpCat.{u} (Spec R)} (p : I ⟶ Q) [Epi p]
    (q : Q.obj.obj (op ⊤)) :
    ∃ (n : ℕ) (f : Fin n → R)
      (s : ∀ i, I.obj.obj (op (PrimeSpectrum.basicOpen (f i)))),
      (⨆ i, PrimeSpectrum.basicOpen (f i)) = ⊤ ∧
      Ideal.span (Set.range f) = ⊤ ∧
      ∀ i, p.hom.app (op (PrimeSpectrum.basicOpen (f i))) (s i) =
        Q.obj.map (homOfLE (show PrimeSpectrum.basicOpen (f i) ≤ ⊤ from le_top)).op q := by
  classical
  have hp : TopCat.Presheaf.IsLocallySurjective p.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi p).mpr inferInstance
  have hx : ∀ x : Spec R, ∃ (f : R), x ∈ PrimeSpectrum.basicOpen f ∧
      ∃ s : I.obj.obj (op (PrimeSpectrum.basicOpen f)),
        p.hom.app (op (PrimeSpectrum.basicOpen f)) s =
          Q.obj.map (homOfLE (show PrimeSpectrum.basicOpen f ≤ ⊤ from le_top)).op q := by
    intro x
    obtain ⟨U, hU, ⟨s, hs⟩, hxU⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff p.hom).mp hp ⊤ q x (by trivial)
    obtain ⟨V, ⟨f, rfl⟩, hxf, hfU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨f, hxf, I.obj.map (homOfLE hfU).op s, ?_⟩
    have hn := congrArg (fun k => k s) (p.hom.naturality (homOfLE hfU).op)
    change p.hom.app (op (PrimeSpectrum.basicOpen f))
        (I.obj.map (homOfLE hfU).op s) =
      Q.obj.map (homOfLE hfU).op (p.hom.app (op U) s) at hn
    rw [hn, hs]
    exact TopCat.Presheaf.restrict_restrict hfU hU q
  let : CompactSpace (Spec R) := inferInstanceAs (CompactSpace (PrimeSpectrum R))
  choose f hf s hs using hx
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Spec R => ((show (Spec R).Opens from PrimeSpectrum.basicOpen (f x)) : Set (Spec R)))
    (fun x => (PrimeSpectrum.basicOpen (f x)).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hf x⟩)
  let e := t.equivFin
  let fs : Fin t.card → R := fun i => f (e.symm i)
  let ss : ∀ i, I.obj.obj (op (PrimeSpectrum.basicOpen (fs i))) := fun i => s (e.symm i)
  have hcover : (⨆ i, PrimeSpectrum.basicOpen (fs i)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    change f y ∉ x.asIdeal at hxy
    exact Opens.mem_iSup.mpr ⟨e ⟨y, hyt⟩, by simpa [fs] using hxy⟩
  refine ⟨t.card, fs, ss, hcover, PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hcover, ?_⟩
  intro i
  exact hs (e.symm i)

end WP.AlgebraicGeometry.AffineH1

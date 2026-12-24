import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyRelabeling
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicArbitraryBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Equivalence

/-! Relabelling the original stable-family groupoids over varying base schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ}

local notation "Families" => StableMarkedCurveFamily S g n

/-- The two successive permutations reorder the same actual marked sections
as their composite. The identification acts by the identity on the curve. -/
def relabelStableFamilyFunctor_compIso (σ τ : Equiv.Perm (Fin n)) :
    relabelStableFamilyFunctor (S := S) (g := g) σ ⋙ relabelStableFamilyFunctor τ ≅
      relabelStableFamilyFunctor (τ.trans σ) :=
  NatIso.ofComponents (fun F => asIso (show
    relabelStableFamily (relabelStableFamily F σ) τ ⟶ relabelStableFamily F (τ.trans σ) from
    ⟨Iso.refl _, Category.id_comp _, fun j => by
      change F.prestable.marks (σ (τ j)) ≫ 𝟙 _ = F.prestable.marks (σ (τ j))
      exact Category.comp_id _⟩)) (by
    intro F G a
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    change a.iso.hom ≫ 𝟙 G.prestable.curve = 𝟙 F.prestable.curve ≫ a.iso.hom
    rw [Category.comp_id, Category.id_comp])

/-- Applying the inverse permutation recovers the original family naturally
in its marked isomorphisms. -/
def relabelStableFamilyFunctor_cancelIso (σ : Equiv.Perm (Fin n)) :
    relabelStableFamilyFunctor (S := S) (g := g) σ ⋙ relabelStableFamilyFunctor σ.symm ≅
      𝟭 Families :=
  NatIso.ofComponents (fun F => relabelStableFamily_cancel F σ) (fun {F G} a => by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    change a.iso.hom ≫ 𝟙 G.prestable.curve = 𝟙 F.prestable.curve ≫ a.iso.hom
    rw [Category.comp_id, Category.id_comp])

/-- A permutation of the actual marked sections gives an equivalence on each
stable-family groupoid, with inverse given by the inverse permutation. -/
def relabelStableFamilyEquivalence (σ : Equiv.Perm (Fin n)) : Families ≌ Families :=
  CategoryTheory.Equivalence.mk (relabelStableFamilyFunctor σ)
    (relabelStableFamilyFunctor σ.symm)
    (relabelStableFamilyFunctor_cancelIso σ).symm
    (relabelStableFamilyFunctor_cancelIso σ.symm)

/-- The original Cartesian base-change functors intertwine relabelling by a
natural isomorphism, whose components preserve the underlying pullback schemes. -/
def relabelStableFamilyCartesianIso (σ : Equiv.Perm (Fin n)) (f : T ⟶ S) :
    cartesianStableFamilyFunctor (g := g) (n := n) f ⋙ relabelStableFamilyFunctor σ ≅
      relabelStableFamilyFunctor σ ⋙ cartesianStableFamilyFunctor f :=
  NatIso.ofComponents (fun F => relabelStableFamily_cartesianIso F σ f) (fun {F G} a => by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    let k := ((cartesianStableFamilyFunctor f).map a).iso.hom
    exact (Category.comp_id k).trans (Category.id_comp k).symm)

/-- A permutation of a list of degrees reindexes the actual marking set.
Equal degrees may occur with any multiplicity. -/
theorem exists_markingPerm_of_degreePerm (d e : Fin n → ℤ)
    (h : (List.ofFn d).Perm (List.ofFn e)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, d (σ i) = e i := by
  have hf (a : ℤ) : Fintype.card {i // e i = a} = Fintype.card {i // d i = a} := by
    have hc := (h.symm.map (fun k => if k = a then (1 : ℕ) else 0)).sum_eq
    simpa only [Fintype.card_subtype, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      Finset.sum_boole, Nat.cast_id] using hc
  let u (a : ℤ) := Fintype.equivOfCardEq (hf a)
  exact ⟨Equiv.ofFiberEquiv u, Equiv.ofFiberEquiv_map u⟩

/-- The entire effective marking divisor is unchanged by the relabelling equivalence. -/
theorem actualStableMarkingDivisorIdeal_relabel (F : Families) (σ : Equiv.Perm (Fin n)) :
    actualStableMarkingDivisorIdeal (relabelStableFamily F σ) = actualStableMarkingDivisorIdeal F :=
  Equiv.prod_comp σ (fun j => (F.prestable.marks j).ker)

/-- The logarithmic twist is formed from the same ideal on the same curve. -/
theorem actualStableMarkedLogarithmicTwist_relabel (F : Families)
    (σ : Equiv.Perm (Fin n)) (M : F.prestable.curve.Modules) :
    actualStableMarkedLogarithmicTwist (relabelStableFamily F σ) M =
      actualStableMarkedLogarithmicTwist F M := by
  let T (I : F.prestable.curve.IdealSheafData) :=
    WP.Geometry.ModuleHomSheaf.homSheaf F.prestable.curve
      (WP.Geometry.SectionConormal.ideal I.subschemeι) M
  exact congrArg T (actualStableMarkingDivisorIdeal_relabel F σ)

/-- In particular the actual relative canonical line twisted by the marked
divisor is independent of its ordering over an arbitrary affine base. -/
theorem actualStableCanonicalLogarithmicLine_relabel {R : Type} [CommRing R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (σ : Equiv.Perm (Fin n)) :
    actualStableCanonicalLogarithmicLine_arbitraryBase (relabelStableFamily F σ) =
      actualStableCanonicalLogarithmicLine_arbitraryBase F :=
  actualStableMarkedLogarithmicTwist_relabel F σ (actualStableCanonicalModuleLine_arbitraryBase F)

/-- The same permutation of the actual sections carries the ordered
cotangent data with their degrees, and preserves the weighted divisor. -/
theorem exists_actualStableMarkedRelabelling_of_degreePerm
    (d e : Fin n → ℤ) (h : (List.ofFn d).Perm (List.ofFn e)) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, d (σ i) = e i) ∧
      ∀ (F : Families),
        (∀ i, WP.Geometry.SectionConormal.conormal
            (((relabelStableFamilyEquivalence σ).functor.obj F).prestable.marks i) =
          WP.Geometry.SectionConormal.conormal (F.prestable.marks (σ i))) ∧
        (∏ i, (((relabelStableFamilyEquivalence σ).functor.obj F).prestable.marks i).ker ^
          (e i).toNat) = ∏ i, (F.prestable.marks i).ker ^ (d i).toNat := by
  obtain ⟨σ, hσ⟩ := exists_markingPerm_of_degreePerm d e h
  refine ⟨σ, hσ, fun F => ⟨fun _ => rfl, ?_⟩⟩
  have he : e = d ∘ σ := funext fun i => (hσ i).symm
  rw [he]
  exact Equiv.prod_comp σ (fun i => (F.prestable.marks i).ker ^ (d i).toNat)

end WP.AlgebraicGeometry.MarkedCurves

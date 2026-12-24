import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.FiniteBigChild

/-! Fubini splitting at an ACTUAL black port. This is a measurable equivalence
of the fixed child-array carriers and preserves their actual Boltzmann product
measures. No finite/infinite likelihood is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

open Classical in
def childrenSplit (p : PatchShape) (I : BlackPort p) :
    FiniteChildren p ≃ᵐ FiniteTree × OtherChildren p I where
  toEquiv := Equiv.funSplitAt I FiniteTree
  measurable_toFun := (measurable_pi_apply I).prodMk
    (measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val))
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases h : j = I
    · subst j
      simpa [Equiv.funSplitAt,Equiv.piSplitAt] using
        (measurable_fst : Measurable (Prod.fst : FiniteTree × OtherChildren p I → _))
    · convert (measurable_pi_apply (⟨j,h⟩ : OtherPort p I)).comp
        (measurable_snd : Measurable (Prod.snd : FiniteTree × OtherChildren p I → _)) using 1
      funext q
      simp [Equiv.funSplitAt,Equiv.piSplitAt,h]

theorem childrenSplit_apply (p : PatchShape) (I : BlackPort p) (c : FiniteChildren p) :
    childrenSplit p I c = (c I,fun j => c j.val) := rfl

theorem childrenSplit_measurePreserving (p : PatchShape) (I : BlackPort p) :
    MeasurePreserving (childrenSplit p I)
      (Measure.pi (fun _ : BlackPort p => ordinaryChildLaw))
      (ordinaryChildLaw.prod (Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw))) := by
  classical
  letI : Unique {j : BlackPort p // j = I} :=
    ⟨⟨I,rfl⟩,fun j => Subtype.ext j.property⟩
  have h₁ := measurePreserving_piEquivPiSubtypeProd
    (fun _ : BlackPort p => ordinaryChildLaw) (fun j => j = I)
  have h₂ := (measurePreserving_piUnique
    (fun _ : {j : BlackPort p // j = I} => ordinaryChildLaw)).prod
      (MeasurePreserving.id (Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw)))
  have h₁' : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BlackPort p => FiniteTree) (fun j => j = I))
      (Measure.pi (fun _ : BlackPort p => ordinaryChildLaw))
      ((Measure.pi (fun _ : {j : BlackPort p // j = I} => ordinaryChildLaw)).prod
        (Measure.pi (fun _ : OtherPort p I => ordinaryChildLaw))) := by
    convert h₁ using 1 <;> congr!
  convert h₂.comp h₁' using 1
  funext c
  rfl

theorem forestLeafCount_split (d : FiniteForestSeed) (I : BlackPort d.1) :
    forestLeafCount d = (d.2.2 I).1.numLeaves +
      completeSideMass (completeForPort d.1 I d.2) := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (fun j : BlackPort d.1 => j = I)
    (fun j => (d.2.2 j).1.numLeaves)
  have hsingle := @Fintype.sum_subsingleton ℕ {j : BlackPort d.1 // j = I}
    (Subtype.fintype _) inferInstance inferInstance
    (fun j => (d.2.2 j.val).1.numLeaves) ⟨I,rfl⟩
  rw [hsingle] at hs
  have hs' : (d.2.2 I).1.numLeaves +
      (∑ j : OtherPort d.1 I, (d.2.2 j.val).1.numLeaves) =
      ∑ j : BlackPort d.1, (d.2.2 j).1.numLeaves := by
    convert hs using 1 <;> congr!
  dsimp [forestLeafCount,completeSideMass,completeForPort]
  omega

theorem bigChild_size (n : ℕ) (d : FiniteForestSeed) (hsize : forestLeafCount d = n)
    (I : BlackPort d.1) :
    (d.2.2 I).1.numLeaves = n - completeSideMass (completeForPort d.1 I d.2) := by
  have h := forestLeafCount_split d I
  omega

end WP.V5.Brownian.BC.StarFactor

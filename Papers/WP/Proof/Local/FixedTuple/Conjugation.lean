import Papers.WP.Proof.Local.FixedTuple.FiniteSum

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Classical
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

lemma group_comap_conjugate (Gamma : SurfaceGroup) (g : Deck Gamma) :
    Gamma.val.group.comap (MulAut.conj (g : PSL2)).toMonoidHom=Gamma.val.group := by
  ext x
  change ((g : PSL2)*x*(g : PSL2)⁻¹ ∈ Gamma.val.group) ↔ x ∈ Gamma.val.group
  constructor
  · intro hx
    have hh := Gamma.val.group.mul_mem (Gamma.val.group.mul_mem (Gamma.val.group.inv_mem g.property) hx) g.property
    convert hh using 1
    group
  · intro hx
    exact Gamma.val.group.mul_mem (Gamma.val.group.mul_mem g.property hx)
      (Gamma.val.group.inv_mem g.property)

lemma primitive_conjugate (Gamma : SurfaceGroup) (g : Deck Gamma) (a : PSL2)
    (ha : IsPrimitiveIn Gamma.val.group a) :
    IsPrimitiveIn Gamma.val.group ((g : PSL2)*a*(g : PSL2)⁻¹) := by
  apply (RootWindow.primitive_comap_equiv Gamma.val.group (MulAut.conj (g : PSL2)) a).mp
  rwa [group_comap_conjugate]

def conjugateTuple (Gamma : SurfaceGroup) (j : ℕ) (g : Deck Gamma)
    (a : PrimitiveDeckTuple Gamma j) : PrimitiveDeckTuple Gamma j :=
  ⟨fun i => g*a.val i*g⁻¹,by
    constructor
    · exact (MulAut.conj g).injective.comp a.property.1
    · intro i
      exact primitive_conjugate Gamma g _ (a.property.2 i)⟩

def conjugateTupleEquiv (Gamma : SurfaceGroup) (j : ℕ) (g : Deck Gamma) :
    PrimitiveDeckTuple Gamma j ≃ PrimitiveDeckTuple Gamma j where
  toFun := conjugateTuple Gamma j g
  invFun := conjugateTuple Gamma j g⁻¹
  left_inv a := by
    apply Subtype.ext
    funext i
    dsimp [conjugateTuple]
    group
  right_inv a := by
    apply Subtype.ext
    funext i
    dsimp [conjugateTuple]
    group

lemma read_conjugateTuple (Gamma : SurfaceGroup) (j : ℕ) (g : Deck Gamma)
    (h : PSL2) (a : PrimitiveDeckTuple Gamma j) :
    readTuple Gamma j ((g : PSL2)*h) (conjugateTuple Gamma j g a)=readTuple Gamma j h a := by
  funext i
  dsimp [readTuple,conjugateTuple]
  group

/-- The standard intrinsic-subset condition is explicit on ACTUAL tuples.
It asserts no support reconstruction, counting identity or statistical law. -/
def ConjugationInvariant (Gamma : SurfaceGroup) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) : Prop :=
  ∀ (g : Deck Gamma) (a : PrimitiveDeckTuple Gamma j), conjugateTuple Gamma j g a ∈ S ↔ a ∈ S

/-- Intrinsic conjugation invariance DERIVES representative invariance of
the Borel raw-frame sum; the latter is not an assumed observable field. -/
theorem tupleSum_deck_mul (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (S : Set (PrimitiveDeckTuple Gamma j)) (hS : ConjugationInvariant Gamma j S)
    (f : (Fin j → PSL2) → ℝ≥0∞) (g : Deck Gamma) (h : PSL2) :
    tupleSum Gamma R j S f ((g : PSL2)*h)=tupleSum Gamma R j S f h := by
  rw [tupleSum,tupleSum,←(conjugateTupleEquiv Gamma j g).tsum_eq]
  apply tsum_congr
  intro a
  have hw : (g : PSL2)*h ∈ windowFrames Gamma R j (conjugateTuple Gamma j g a) ↔
      h ∈ windowFrames Gamma R j a := by
    change (∀ i, readTuple Gamma j ((g : PSL2)*h) (conjugateTuple Gamma j g a) i ∈ window R) ↔ _
    rw [read_conjugateTuple]
    rfl
  change (if conjugateTuple Gamma j g a ∈ S then _ else _)=_
  rw [hS g a]
  by_cases hs : a ∈ S
  · simp only [hs,ite_true,Set.indicator_apply]
    change (if (g : PSL2)*h ∈ windowFrames Gamma R j (conjugateTuple Gamma j g a) then
      f (readTuple Gamma j ((g : PSL2)*h) (conjugateTuple Gamma j g a)) else 0)=_
    rw [hw,read_conjugateTuple]
  · simp only [hs,ite_false]

end WP.V5.Local.FixedTuple

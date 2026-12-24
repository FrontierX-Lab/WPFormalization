import Papers.WP.Proof.Local.FixedTuple.Borel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical
namespace WP.V5.Local.FixedTuple
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof

lemma readTuple_primitive (Gamma : SurfaceGroup) (j : ℕ) (h : PSL2)
    (a : PrimitiveDeckTuple Gamma j) (i : Fin j) :
    IsPrimitiveIn (frameDeck Gamma h) (readTuple Gamma j h a i) := by
  apply (RootWindow.primitive_comap_equiv Gamma.val.group (MulAut.conj h) _).mpr
  have he : (MulAut.conj h) (readTuple Gamma j h a i)=(a.val i : PSL2) := by
    dsimp [readTuple]
    group
  rw [he]
  exact a.property.2 i

lemma readTuple_injective (Gamma : SurfaceGroup) (j : ℕ) (h : PSL2)
    (a : PrimitiveDeckTuple Gamma j) : Function.Injective (readTuple Gamma j h a) := by
  intro i l he
  apply a.property.1
  apply Subtype.ext
  have hh := congrArg (fun x : PSL2 => h*x*h⁻¹) he
  simpa [readTuple,mul_assoc] using hh

/-- Actual finite ordered atoms -> actual primitive deck tuple. -/
def unreadTuple (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ) (h : PSL2)
    (t : OrderedTuple (framedConfiguration Gamma R h).atoms j) : PrimitiveDeckTuple Gamma j :=
  ⟨fun i => ⟨h*(t.val i).val*h⁻¹,((mem_primitiveConfigurationExact (reframedSurface Gamma h) R _).mp
      (t.val i).property).1.1⟩,by
    constructor
    · intro i l he
      apply t.property
      apply Subtype.ext
      have hh := congrArg (fun x : Deck Gamma => h⁻¹*(x : PSL2)*h) he
      simpa [mul_assoc] using hh
    · intro i
      exact (RootWindow.primitive_comap_equiv Gamma.val.group (MulAut.conj h) _).mp
        (((mem_primitiveConfigurationExact (reframedSurface Gamma h) R _).mp (t.val i).property).1)⟩

@[simp] lemma read_unreadTuple (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ) (h : PSL2)
    (t : OrderedTuple (framedConfiguration Gamma R h).atoms j) (i : Fin j) :
    readTuple Gamma j h (unreadTuple Gamma R j h t) i=(t.val i).val := by
  dsimp [readTuple,unreadTuple]
  group

/-- Exact finite ordered-primitive-window tuple/deck tuple bijection, valid
also for j=0. No injectivity is imposed on arbitrary test inputs. -/
def windowTupleEquiv (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ) (h : PSL2) :
    OrderedTuple (framedConfiguration Gamma R h).atoms j ≃
      {a : PrimitiveDeckTuple Gamma j // h ∈ windowFrames Gamma R j a} where
  toFun t := ⟨unreadTuple Gamma R j h t,fun i => by
    rw [read_unreadTuple]
    exact ((mem_primitiveConfigurationExact (reframedSurface Gamma h) R _).mp (t.val i).property).2⟩
  invFun a := ⟨fun i => ⟨readTuple Gamma j h a.val i,
    (mem_primitiveConfigurationExact (reframedSurface Gamma h) R _).mpr
      ⟨readTuple_primitive Gamma j h a.val i,a.property i⟩⟩,fun _ _ he =>
        readTuple_injective Gamma j h a.val (congrArg Subtype.val he)⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact read_unreadTuple Gamma R j h t i
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Subtype.ext
    dsimp [unreadTuple,readTuple]
    group

end WP.V5.Local.FixedTuple

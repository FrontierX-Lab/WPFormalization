import Papers.WP.Proof.Spectral.Funnel.WaistBorel.Words
import Mathlib.Algebra.Group.Conj

/-! Fixed conjugacy indices; primitivity is algebraic and independent of the
waist. Hyperbolicity is a genuine Borel matrix-trace condition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Spectral.FunnelWaistBorel
open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.Axial
open scoped UpperHalfPlane MatrixGroups
universe u v

def NoPower {G : Type u} [Group G] (g : G) : Prop :=
  ∀a : G,∀m : ℕ,2 ≤ m → a^m≠g

theorem noPower_equiv_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G≃*H) (g : G) : NoPower (e g) ↔ NoPower g := by
  constructor
  · intro hp a m hm he
    exact hp (e a) m hm ((map_pow e a m).symm.trans (congrArg e he))
  · intro hp a m hm he
    exact hp (e.symm a) m hm ((map_pow e.symm a m).symm.trans
      ((congrArg e.symm he).trans (e.symm_apply_apply g)))

theorem noPower_isConj {G : Type u} [Group G] {x y : G} (h : IsConj x y) :
    NoPower x ↔ NoPower y := by
  obtain ⟨c,hc⟩ := isConj_iff.mp h
  have he : (MulAut.conj c) x=y := hc
  exact he ▸ (noPower_equiv_iff (MulAut.conj c) x).symm

abbrev WordClass := ConjClasses (FreeGroup Bool)

instance wordClass_countable : Countable WordClass :=
  (ConjClasses.mk_surjective (α:=FreeGroup Bool)).countable

def classWord (C : WordClass) : FreeGroup Bool := C.out

theorem classWord_class (C : WordClass) : ConjClasses.mk (classWord C)=C :=
  Quotient.out_eq C

theorem classWord_mk_isConj (x : FreeGroup Bool) :
    IsConj (classWord (ConjClasses.mk x)) x :=
  ConjClasses.mk_eq_mk_iff_isConj.mp (classWord_class (ConjClasses.mk x))

def classLength (s : ℝ) (C : WordClass) : ℝ := wordLength s (classWord C)

def Active (s : ℝ) (C : WordClass) : Prop :=
  NoPower (classWord C) ∧ 2 < |Matrix.trace (wordMatrix s (classWord C)).val|

theorem active_measurableSet (C : WordClass) : MeasurableSet {s : ℝ | Active s C} := by
  classical
  by_cases hp : NoPower (classWord C)
  · simpa only [Active,hp,true_and] using
      (measurableSet_lt measurable_const ((wordTrace_continuous (classWord C)).abs.measurable)
        : MeasurableSet {s : ℝ | 2 < |Matrix.trace (wordMatrix s (classWord C)).val|})
  · have he : {s : ℝ | Active s C}=∅ := by
      ext s
      exact ⟨fun hs => False.elim (hp hs.1),fun hs => False.elim hs⟩
    exact he.symm ▸ MeasurableSet.empty

theorem classLength_measurable (C : WordClass) : Measurable (fun s : ℝ => classLength s C) :=
  wordLength_measurable (classWord C)

theorem wordTrace_isConj (s : ℝ) {x y : FreeGroup Bool} (h : IsConj x y) :
    Matrix.trace (wordMatrix s x).val=Matrix.trace (wordMatrix s y).val := by
  obtain ⟨P,hP⟩ := isConj_iff.mp
    ((WP.V5.Spectral.FunnelPingPongProof.sourceHom (2*Real.cosh (s/4))).map_isConj h)
  exact (trace_conjugate (wordMatrix s x) P).symm.trans
    (congrArg (fun M : SL(2,ℝ) => Matrix.trace M.val) hP)

theorem wordLength_isConj (s : ℝ) {x y : FreeGroup Bool} (h : IsConj x y) :
    wordLength s x=wordLength s y :=
  congrArg (fun t : ℝ => 2*Real.arcosh (|t|/2)) (wordTrace_isConj s h)

end WP.V5.Spectral.FunnelWaistBorel

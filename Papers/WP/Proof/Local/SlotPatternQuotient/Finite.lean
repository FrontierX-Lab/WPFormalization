import Papers.WP.Proof.Local.V5SlotPatterns
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The FULL finite space of original source slot patterns. Its proof fields
are not extra data and no quotient or symmetry factors are postulated. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.SlotQuotient
open WP.V5.Local
variable {k : ℕ}

theorem pattern_ext (p q : SlotPattern k) (hp : p.pairs=q.pairs) (hb : p.blocks=q.blocks) : p=q := by
  cases p
  cases q
  cases hp
  cases hb
  rfl

def patternData (p : SlotPattern k) : Finset (Finset (Fin k))×Finset (Finset (Fin k)) :=
  (p.pairs,p.blocks)

theorem patternData_injective : Function.Injective (patternData (k:=k)) := by
  intro p q he
  exact pattern_ext p q (congrArg Prod.fst he) (congrArg Prod.snd he)

instance patternFinite : Fintype (SlotPattern k) := Fintype.ofInjective patternData patternData_injective
instance patternDecidableEq : DecidableEq (SlotPattern k) := Classical.decEq _

def mapSlots (sigma : Equiv.Perm (Fin k)) (s : Finset (Fin k)) : Finset (Fin k) :=
  s.map sigma.toEmbedding

@[simp] theorem mem_mapSlots (sigma : Equiv.Perm (Fin k)) (s : Finset (Fin k)) (i : Fin k) :
    i∈mapSlots sigma s ↔ sigma.symm i∈s := by simp [mapSlots]

@[simp] theorem card_mapSlots (sigma : Equiv.Perm (Fin k)) (s : Finset (Fin k)) :
    (mapSlots sigma s).card=s.card := Finset.card_map _

theorem mapSlots_injective (sigma : Equiv.Perm (Fin k)) : Function.Injective (mapSlots sigma) := by
  intro s t he
  ext i
  have hi:=Finset.ext_iff.mp he (sigma i)
  simpa only [mem_mapSlots,Equiv.symm_apply_apply] using hi

@[simp] theorem mapSlots_one (s : Finset (Fin k)) : mapSlots 1 s=s := by ext i;simp [Equiv.Perm.one_def]
@[simp] theorem mapSlots_mul (sigma tau : Equiv.Perm (Fin k)) (s : Finset (Fin k)) :
    mapSlots (sigma*tau) s=mapSlots sigma (mapSlots tau s) := by ext i;simp [Equiv.Perm.mul_def]

theorem mapSlots_disjoint (sigma : Equiv.Perm (Fin k)) {s t : Finset (Fin k)}
    (hd : Disjoint s t) : Disjoint (mapSlots sigma s) (mapSlots sigma t) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp hd ((mem_mapSlots _ _ _).mp hi) ((mem_mapSlots _ _ _).mp hj)
end WP.V5.SlotQuotient

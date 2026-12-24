import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickTail

/-! At most one old label can be discarded at the cost of contracting the new mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}



namespace Tail

local notation "o" => IsLocalRing.closedPoint ℂ

variable {F : StableMarkedCurveFamily k g n} {D : StableMarkedCurveFamily k 0 3}
    {G : StableMarkedCurveFamily k g (n + 1)} {t : Fin n}
    (H : Split F t D G)


variable [NeZero n] (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (hr : 2 < 2 * g + n) (x : Point A.base)

def exchange (i : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (i.succ, Equiv.swap 0 i)

@[simp] theorem exchange_zero (i : Fin n) : exchange i 0 = i.succ :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

@[simp] theorem exchange_one (i : Fin n) : exchange i (Fin.succ 0) = 0 := by
  rw [exchange,Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_apply_left,Equiv.swap_apply_right]

abbrev exchanging (i : Fin n) : Family g (n + 1) :=
  ⟨A.base,A.noetherian,A.ground,relabelStableFamily A.family (exchange i)⟩

local notation "M" => cartesianStableFamily A.family x


omit [IsAffine A.base] [IsReduced A.base] in
theorem exchange_mark (i : Fin n) (a : Fin (n + 1)) :
    (cartesianStableFamily (exchanging A i).family x).prestable.marks a =
      (M).prestable.marks (exchange i a) := rfl

theorem tail_irreducible (y : k ⟶ k) :
    IrreducibleSpace (cartesianStableFamily three y).prestable.curve := by
  let _ : Smooth three.prestable.projection := actualStableTrinionFamily_smooth (𝟙 k) three
  let _ : Smooth (𝟙 _ ≫ three.prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension three (𝟙 _)
  rw [Category.id_comp] at hd
  exact actualMarkedIrreducibleFibres_of_smooth (𝟙 k) three ℂ y

theorem unique_contracted {i j : Fin n} (hi : meet (exchanging A i) hr 0 x)
    (hj : meet (exchanging A j) hr 0 x) : i = j := by
  obtain ⟨I,_⟩ := collision_split (exchanging A i) hr 0 x hi
  obtain ⟨J,_⟩ := collision_split (exchanging A j) hr 0 x hj
  let _ := tail_irreducible (x ≫ A.ground)
  obtain ⟨L,hL,ha,hb⟩ := I.end_pair
  rw [exchange_mark,exchange_one] at ha
  rw [exchange_mark,exchange_zero] at hb
  let s := (exchange j).symm i.succ
  have h' : (cartesianStableFamily (exchanging A j).family x).prestable.marks s o ∈ L := by
    rw [exchange_mark,show s = (exchange j).symm i.succ from rfl,Equiv.apply_symm_apply]
    exact hb
  have h := J.terminal L hL (by rw [exchange_mark,exchange_one]; exact ha) s h'
  have he : exchange j s = i.succ := Equiv.apply_symm_apply _ _
  rcases h with hs | hs
  · rw [hs,exchange_zero] at he
    exact Fin.succ_injective _ he.symm
  rw [hs,exchange_one] at he
  exact (Fin.succ_ne_zero i he.symm).elim

theorem choose_old (hn : 1 < n) :
    ∃ i : Fin n, ¬ meet (exchanging A i) hr 0 x := by
  by_contra! h
  let i : Fin n := ⟨1,hn⟩
  have he := unique_contracted A hr x (h i) (h 0)
  have hf : i.val = 0 := congrArg Fin.val he
  exact one_ne_zero hf

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

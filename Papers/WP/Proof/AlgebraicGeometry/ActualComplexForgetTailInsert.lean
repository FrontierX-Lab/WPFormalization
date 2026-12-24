import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedStableChart
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionClassification

/-! Ordered insertion of a fixed three-point tail at any specified surviving mark. -/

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

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

variable {m : ℕ}

def put (t : Fin (m + 1)) : Fin (m + 2) → Fin (m + 2) :=
  Fin.cases (Fin.natAdd m (0 : Fin 2))
    (fun j => Fin.lastCases (Fin.natAdd m (1 : Fin 2)) (fun i => Fin.castAdd 2 i)
      (Equiv.swap t (Fin.last m) j))

theorem put_left (t : Fin (m + 1)) (i : Fin m) :
    put t (Equiv.swap t (Fin.last m) i.castSucc).succ = Fin.castAdd 2 i := by
  simp [put]

theorem put_here (t : Fin (m + 1)) : put t t.succ = Fin.natAdd m (1 : Fin 2) := by
  simp [put]

def order (t : Fin (m + 1)) : Equiv.Perm (Fin (m + 2)) := by
  apply Equiv.ofBijective (put t)
  apply (Finite.surjective_iff_bijective).mp
  intro i
  induction i using Fin.addCases with
  | left j => exact ⟨_,put_left t j⟩
  | right j =>
    fin_cases j
    · exact ⟨0,rfl⟩
    exact ⟨_,put_here t⟩

open SepTree.Cutting TopologicalSpace

structure Insert (F : StableMarkedCurveFamily S g n) (t : Fin n)
    (D : StableMarkedCurveFamily S 0 3) where
  family : StableMarkedCurveFamily S g (n + 1)
  i : F.prestable.curve ⟶ family.prestable.curve
  j : D.prestable.curve ⟶ family.prestable.curve
  hi : i ≫ family.prestable.projection = F.prestable.projection
  hj : j ≫ family.prestable.projection = D.prestable.projection
  first : IsClosedImmersion i
  second : IsClosedImmersion j
  meet : IsPullback (F.prestable.marks t) (D.prestable.marks 2) i j
  cover : Set.range i ∪ Set.range j = Set.univ
  fresh : family.prestable.marks 0 = D.prestable.marks 0 ≫ j
  here : family.prestable.marks t.succ = D.prestable.marks 1 ≫ j
  away : ∀ s : Fin n, s ≠ t → family.prestable.marks s.succ = F.prestable.marks s ≫ i

attribute [instance] Insert.first Insert.second

theorem insert [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
    (F : StableMarkedCurveFamily S g n) (t : Fin n)
    (D : StableMarkedCurveFamily S 0 3) : Nonempty (Insert F t D) := by
  cases n with
  | zero => exact Fin.elim0 t
  | succ m =>
    let _ : IsNoetherian S := ⟨⟩
    let _ : Finite (irreducibleComponents S) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    let σ := Equiv.swap t (Fin.last m)
    obtain ⟨B,i,j,hi,hj,hm,_,_,hp,hc,_⟩ := SepTree.Attach.stable_chart_join
      (relabelStableFamily F σ) D
    refine ⟨⟨relabelStableFamily B (order t),i,j,hi,hj,inferInstance,inferInstance,?_,hc,?_,?_,?_⟩⟩
    · have h : σ (Fin.last m) = t := Equiv.swap_apply_right _ _
      rw [← h]
      exact hp
    · change B.prestable.marks (Fin.natAdd m (0 : Fin 2)) = _
      rw [hm]
      exact Fin.addCases_right _
    · change B.prestable.marks (put t t.succ) = _
      rw [put_here,hm]
      exact Fin.addCases_right _
    intro s hs
    have h : σ s ≠ Fin.last m := by
      exact fun he => hs (σ.injective (he.trans (Equiv.swap_apply_left _ _).symm))
    obtain ⟨z,hz⟩ := Fin.eq_castSucc_of_ne_last h
    have h' : σ z.castSucc = s := by rw [hz]; exact Equiv.swap_apply_self _ _ _
    change B.prestable.marks (put t s.succ) = _
    rw [← h',put_left,hm]
    exact Fin.addCases_left _

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

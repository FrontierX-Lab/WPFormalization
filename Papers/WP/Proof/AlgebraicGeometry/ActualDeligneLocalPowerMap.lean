import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRingMap
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! Power maps on all opens and their inversion off the divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite TopologicalSpace

namespace Coefficients

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u v : ∀ i j, Γ(X, O i ⊓ O j)) (c : ∀ i, Γ(X, O i))

local notation "res" => openCoefficientRestriction

def Compatible : Prop :=
  ∀ i j, res (inf_le_left : O i ⊓ O j ≤ O i) (c i) * u i j =
    v i j * res (inf_le_right : O i ⊓ O j ≤ O j) (c j)

abbrev bundle (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)

abbrev factor (d : ℕ) (V : X.Opens) (i : ι) : Γ(X, V ⊓ O i) :=
  res inf_le_right (c i : Γ(X, O i)) ^ d

variable (h : Compatible O u v c) (d : ℕ) (V : X.Opens)

private abbrev leftRes (i j : ι) : Γ(X,V ⊓ O i) →+* Γ(X,V ⊓ (O i ⊓ O j)) :=
  res (inf_le_inf_left _ inf_le_left)

private abbrev rightRes (i j : ι) : Γ(X,V ⊓ O j) →+* Γ(X,V ⊓ (O i ⊓ O j)) :=
  res (inf_le_inf_left _ inf_le_right)

private abbrev pairRes (i j : ι) : Γ(X,O i ⊓ O j) →+* Γ(X,V ⊓ (O i ⊓ O j)) :=
  res inf_le_right

private theorem res_res {P Q T : X.Opens} (k : P ≤ Q) (l : Q ≤ T) (z : Γ(X,T)) :
    res k (res l z) = res (k.trans l) z := by
  rw [openCoefficientRestriction_trans l k]
  rfl

include h in
private theorem intertwine (i j : ι) :
    leftRes O V i j (factor O c d V i) * pairRes O V i j (u i j ^ d) =
      pairRes O V i j (v i j ^ d) * rightRes O V i j (factor O c d V j) := by
  have e := congrArg (pairRes O V i j) (congrArg (fun x : Γ(X,O i ⊓ O j) => x ^ d) (h i j))
  simp only [factor, leftRes, rightRes, pairRes, map_pow, mul_pow, map_mul, res_res] at e ⊢
  exact e

def onSections : Γ(bundle O u d,V) →ₗ[Γ(X,V)] Γ(bundle O v d,V) where
  toFun x := ⟨fun i => factor O c d V i * x.val i, by
    intro i j
    change leftRes O V i j (factor O c d V i * x.val i) =
      pairRes O V i j (v i j ^ d) * rightRes O V i j (factor O c d V j * x.val j)
    have e : leftRes O V i j (x.val i) =
        pairRes O V i j (u i j ^ d) * rightRes O V i j (x.val j) := x.property i j
    rw [map_mul, map_mul, e, ← mul_assoc, intertwine O u v c h d V, mul_assoc]⟩
  map_add' x y := Subtype.ext (funext fun _ => mul_add _ _ _)
  map_smul' r x := by
    apply Subtype.ext
    funext i
    change factor O c d V i * (res (inf_le_left : V ⊓ O i ≤ V) r * x.val i) =
      res (inf_le_left : V ⊓ O i ≤ V) r * (factor O c d V i * x.val i)
    exact mul_left_comm _ _ _

def powerSheafMap : bundle O u d ⟶ bundle O v d :=
  (SheafOfModules.fullyFaithfulForget _).preimage
    { app := fun T => ModuleCat.ofHom (onSections O u v c h d T.unop)
      naturality := by
        intro T W f
        apply ModuleCat.hom_ext
        ext x
        apply Subtype.ext
        funext i
        let k := inf_le_inf_right (O i) (leOfHom f.unop)
        change factor O c d W.unop i * res k (x.val i) =
          res k (factor O c d T.unop i * x.val i)
        rw [map_mul]
        simp only [factor, map_pow, res_res] }

theorem powerSheafMap_top (x : actualZariskiLinePowerSections O u d) :
    (powerSheafMap O u v c h d).app ⊤ x = powerMap O u v c h d x := rfl

theorem powerSheafMap_bijective
    (hc : ∀ i, IsUnit (res (inf_le_right : V ⊓ O i ≤ O i) (c i))) :
    Function.Bijective ((powerSheafMap O u v c h d).app V) := by
  have hu (i : ι) : IsUnit (factor O c d V i) := (hc i).pow d
  constructor
  · intro x y e
    apply Subtype.ext
    funext i
    apply (hu i).mul_left_cancel
    exact congrFun (congrArg Subtype.val e) i
  · intro y
    choose x hx using fun i => (IsUnit.isUnit_iff_mulLeft_bijective.mp (hu i)).2 (y.val i)
    change ∀ i, factor O c d V i * x i = y.val i at hx
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
    intro i j
    change leftRes O V i j (x i) = pairRes O V i j (u i j ^ d) * rightRes O V i j (x j)
    apply ((hu i).map (leftRes O V i j)).mul_left_cancel
    rw [← map_mul, hx, ← mul_assoc, intertwine O u v c h d V, mul_assoc, ← map_mul, hx]
    exact y.property i j

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne

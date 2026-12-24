import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedStable

/-! A valuative contraction forgetting the first of an ordered list of sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {S X Y : Scheme.{0}} {K : Type} [Field K] {g n : ℕ}

/-- A test map is constant on every irreducible part of a fibre through the
mark to be forgotten. This condition makes the induction compatible with retractions. -/
def Constant (p : X ⟶ S) (a : S ⟶ X) (f : X ⟶ Y) : Prop :=
  ∀ (z : S) (C : Set X), IsIrreducible C → a z ∈ C → (∀ x ∈ C, p x = z) →
    ∀ x ∈ C, f x = f (a z)

def Descends (p : X ⟶ S) (a : S ⟶ X) (c : X ⟶ Y) : Prop :=
  ∀ {W : Scheme.{0}} (f : X ⟶ W), Constant p a f → ∃ v : Y ⟶ W, c ≫ v = f

def Retained (y : pt K ⟶ S) (D : PointedPrestableFamily S g (n + 1)) : Prop :=
  let q := pullback.snd D.projection y
  let a := fun t : Fin n => fibreMarks D y t.succ
  Finite (MarkedFamilyIso q q a a)

/-- Contraction over the same base, invertible at a prescribed field fibre
if the surviving markings already make that fibre stable. -/
def Step (y : pt K ⟶ S) (D : StableMarkedCurveFamily S g (n + 1)) : Prop :=
  ∃ (F : StableMarkedCurveFamily S g n) (c : D.prestable.curve ⟶ F.prestable.curve)
    (hc : c ≫ F.prestable.projection = D.prestable.projection),
    Surjective c ∧ (∀ t : Fin n, D.prestable.marks t.succ ≫ c = F.prestable.marks t) ∧
    (Retained y D.prestable → IsIso (fibreMap y c hc)) ∧
    Descends D.prestable.projection (D.prestable.marks 0) c

variable {T : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {c : X ⟶ Y} {a : S ⟶ X}

theorem lift_point (W : Scheme.{0}) (w : W) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (b : pt L ⟶ W),
      b (IsLocalRing.closedPoint L) = w := by
  let k := W.residueField w
  let L := AlgebraicClosure k
  let t := Spec.algebraMap k L
  exact ⟨L,inferInstance,inferInstance,t ≫ W.fromSpecResidueField w,
    W.fromSpecResidueField_apply w (t (IsLocalRing.closedPoint L))⟩

/-- The equality relation on the original topological spaces is detected on
algebraically closed field points of the kernel pair. -/
theorem compare (hc : c ≫ q = p) (f : X ⟶ T)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : pt L ⟶ S)
      (u v : pt L ⟶ X), u ≫ p = y → v ≫ p = y → u ≫ c = v ≫ c →
        (u ≫ f) (IsLocalRing.closedPoint L) = (v ≫ f) (IsLocalRing.closedPoint L))
    (x z : X) (he : c x = c z) : f x = f z := by
  obtain ⟨w,hw,hz⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback c c) x z he
  obtain ⟨L,_,_,b,hb⟩ := lift_point _ w
  let u := b ≫ pullback.fst c c
  let v := b ≫ pullback.snd c c
  have h₁ : u ≫ c = v ≫ c := by
    exact (Category.assoc b _ c).trans
      ((congrArg (b ≫ ·) (pullback.condition (f := c) (g := c))).trans
        (Category.assoc b _ c).symm)
  have h₂ : v ≫ p = u ≫ p := by
    rw [← hc,← Category.assoc v,← Category.assoc u,h₁]
  have eq := h L (u ≫ p) u v rfl h₂ h₁
  change f (pullback.fst c c (b (IsLocalRing.closedPoint L))) =
    f (pullback.snd c c (b (IsLocalRing.closedPoint L))) at eq
  rw [hb,hw,hz] at eq
  exact eq

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

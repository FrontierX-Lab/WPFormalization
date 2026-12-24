import Papers.WP.Proof.AlgebraicGeometry.ActualPencilParameterPullback

/-! Representing ordered sections before restricting to the stable locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

structure OrderedProduct (p : X ⟶ S) (n : ℕ) where
  base : Scheme.{0}
  down : base ⟶ S
  proper : IsProper down
  flat : Flat down
  point : Fin n → (base ⟶ X)
  point_base : ∀ j, point j ≫ p = down
  factors : ∀ {T : Scheme.{0}} (b : T ⟶ S) (x : Fin n → (T ⟶ X)), (∀ j, x j ≫ p = b) →
    ∃! u : T ⟶ base, u ≫ down = b ∧ ∀ j, u ≫ point j = x j

namespace OrderedProduct

def empty (p : X ⟶ S) : OrderedProduct p 0 where
  base := S
  down := 𝟙 _
  proper := inferInstance
  flat := inferInstance
  point := Fin.elim0
  point_base := fun j => Fin.elim0 j
  factors b _ _ := ⟨b, ⟨Category.comp_id _, fun j => Fin.elim0 j⟩,
    fun _ h => (Category.comp_id _).symm.trans h.1⟩

variable [IsProper p] [Flat p]

def insert (D : OrderedProduct p n) : OrderedProduct p (n + 1) where
  base := pullback p D.down
  down := pullback.snd p D.down ≫ D.down
  proper := by let _ := D.proper; infer_instance
  flat := by let _ := D.flat; infer_instance
  point := Fin.cons (pullback.fst p D.down) (fun j => pullback.snd p D.down ≫ D.point j)
  point_base := by
    intro i
    cases i using Fin.cases with
    | zero => exact pullback.condition
    | succ j => simp [D.point_base]
  factors := by
    intro T b x h
    obtain ⟨v, ⟨hv, hx⟩, hu⟩ := D.factors b (fun j => x j.succ) (fun j => h _)
    let w := pullback.lift (x 0) v ((h 0).trans hv.symm)
    refine ⟨w, ⟨by simp [w, hv], ?_⟩, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact pullback.lift_fst _ _ _
      | succ i => simp [w, hx]
    · rintro z ⟨hz,hx'⟩
      apply pullback.hom_ext
      · simpa [w] using hx' 0
      · rw [show w = _ from rfl, pullback.lift_snd]
        exact hu _ ⟨by rw [Category.assoc]; exact hz,
          fun i => by simpa [Category.assoc] using hx' i.succ⟩

def build (p : X ⟶ S) [IsProper p] [Flat p] : (n : ℕ) → OrderedProduct p n
  | 0 => empty p
  | n + 1 => insert (build p n)

end OrderedProduct

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

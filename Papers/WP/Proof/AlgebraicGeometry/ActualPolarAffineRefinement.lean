import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Properties

/-! A finite affine refinement of the Cartier chart and its original punctured complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual two opens, with the original Cartier chart first. -/
def actualPolarOpenPair {X : Scheme.{0}} (U V : X.Opens) : Bool → X.Opens
  | false => U
  | true => V

/-- Each label records which original open is covered by its own affine pieces. -/
structure ActualPolarAffineRefinement {X : Scheme.{0}} (U V : X.Opens) where
  count : ℕ
  opens : Fin count → X.Opens
  label : Fin count → Bool
  affine : ∀ i, IsAffineOpen (opens i)
  refines : ∀ i, opens i ≤ actualPolarOpenPair U V (label i)
  covers : ∀ b : Bool, (⨆ i : {i // label i = b}, opens i.val) = actualPolarOpenPair U V b

variable {X Y : Scheme.{0}} {U V : X.Opens}

/-- The affine chart and any quasi-compact punctured complement admit the actual labelled cover. -/
theorem exists_actualPolarAffineRefinement (hU : IsAffineOpen U) (hV : IsCompact (V : Set X)) :
    Nonempty (ActualPolarAffineRefinement U V) := by
  classical
  let J := { W : X.affineOpens // W.val ≤ V }
  let A (j : J) : X.Opens := j.val.val
  have hCover : (V : Set X) ⊆ ⋃ j : J, (A j : Set X) := by
    intro x hx
    obtain ⟨W, hWAff, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hx
    exact Set.mem_iUnion.mpr ⟨⟨⟨W, hWAff⟩, hWV⟩, hxW⟩
  obtain ⟨T, hT⟩ := hV.elim_finite_subcover (fun j : J => (A j : Set X))
    (fun j => (A j).isOpen) hCover
  let I := Unit ⊕ ↥T
  let W : I → X.Opens := Sum.elim (fun _ => U) (fun j => A j.val)
  let b : I → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let e := (Fintype.equivFin I).symm
  let D : ActualPolarAffineRefinement U V := {
    count := Fintype.card I
    opens := W ∘ e
    label := b ∘ e
    affine := fun i => by
      change IsAffineOpen (W (e i))
      cases e i with
      | inl j => exact hU
      | inr j => exact j.val.val.property
    refines := fun i => by
      change W (e i) ≤ actualPolarOpenPair U V (b (e i))
      cases e i with
      | inl j => exact le_rfl
      | inr j => exact j.val.property
    covers := fun k => by
      apply le_antisymm
      · apply iSup_le
        rintro ⟨i, hi⟩
        change b (e i) = k at hi
        change W (e i) ≤ actualPolarOpenPair U V k
        rw [← hi]
        cases e i with
        | inl j => exact le_rfl
        | inr j => exact j.val.property
      · intro x hx
        cases k
        · let i := e.symm (Sum.inl ())
          have hi : b (e i) = false := by rw [e.apply_symm_apply]; rfl
          apply Opens.mem_iSup.mpr
          refine ⟨⟨i, hi⟩, ?_⟩
          change x ∈ W (e i)
          rw [e.apply_symm_apply]
          exact hx
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hT hx)
          obtain ⟨hjT, hxj⟩ := Set.mem_iUnion.mp hj
          let i := e.symm (Sum.inr ⟨j, hjT⟩)
          have hi : b (e i) = true := by rw [e.apply_symm_apply]; rfl
          apply Opens.mem_iSup.mpr
          refine ⟨⟨i, hi⟩, ?_⟩
          change x ∈ W (e i)
          rw [e.apply_symm_apply]
          exact hxj }
  exact ⟨D⟩

/-- Together the two original open covers cover the original scheme. -/
theorem ActualPolarAffineRefinement.iSup_eq_top
    (D : ActualPolarAffineRefinement U V) (h : U ⊔ V = ⊤) : iSup D.opens = ⊤ := by
  have hb (b : Bool) : actualPolarOpenPair U V b ≤ iSup D.opens := by
    rw [← D.covers b]
    exact iSup_le (fun j => le_iSup D.opens j.val)
  exact top_unique (h ▸ sup_le (hb false) (hb true))

/-- The affine cover and both of its labelled subcovers pull back to the actual original opens. -/
def ActualPolarAffineRefinement.pullback (D : ActualPolarAffineRefinement U V)
    (f : Y ⟶ X) [IsAffineHom f] : ActualPolarAffineRefinement (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) where
  count := D.count
  opens i := f ⁻¹ᵁ D.opens i
  label := D.label
  affine i := (D.affine i).preimage f
  refines i := by
    have h (b : Bool) : f ⁻¹ᵁ actualPolarOpenPair U V b =
        actualPolarOpenPair (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) b := by
      cases b <;> rfl
    calc
      _ ≤ f ⁻¹ᵁ actualPolarOpenPair U V (D.label i) := f.preimage_mono (D.refines i)
      _ = _ := h (D.label i)
  covers b := by
    rw [← f.preimage_iSup, D.covers b]
    cases b <;> rfl

end WP.AlgebraicGeometry.MarkedCurves

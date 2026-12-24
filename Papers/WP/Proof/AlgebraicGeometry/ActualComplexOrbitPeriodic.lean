import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitIsolate
import Mathlib.Topology.Homotopy.Lifting

/-! Compact neighbourhoods isolating a chart representative of a marked orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Function
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs) {i : Index Y} {x : Model d}

theorem periodic_finite {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} {s : Set B} (hc : IsCoveringMapOn p s)
    {f : ℝ → B} (hf : Continuous f) (ht : Periodic f 1) (hs : ∀ a, f a ∈ s)
    (he : f 0 ∈ range p) (hfin : (p ⁻¹' {f 0}).Finite) :
    ∃ (k : ℕ) (F : ℝ → E), 0 < k ∧ Continuous F ∧ Periodic F (k : ℝ) ∧
      ∀ a, p (F a) = f a := by
  obtain ⟨e,he⟩ := he
  let α : C(ℝ,B) := ⟨f,hf⟩
  obtain ⟨F,⟨-,hF⟩⟩ := (hc.existsUnique_continuousMap_lifts α (a₀ := 0) he hs).exists
  have h : ∀ a, p (F a) = f a := congrFun hF
  have hp (k : ℕ) : Periodic f (k : ℝ) := by simpa using ht.nat_mul k
  let v : ℕ → ↥(p ⁻¹' {f 0}) := fun n => ⟨F n, by
    change p (F n) = f 0
    rw [h]; simpa using hp n 0⟩
  let _ := hfin.to_subtype
  obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite v
  obtain ⟨i,j,hl,hij⟩ : ∃ i j, i < j ∧ v i = v j := by
    rcases lt_or_gt_of_ne hab with h'|h'
    · exact ⟨a,b,h',heq⟩
    · exact ⟨b,a,h',heq.symm⟩
  let G : C(ℝ,E) := ⟨fun x => F (x + ((j - i : ℕ) : ℝ)), by fun_prop⟩
  have he' : G i = F i := by
    change F _ = _
    rw [Nat.cast_sub hl.le,add_sub_cancel]
    exact congrArg Subtype.val hij.symm
  have hG : p ∘ G = α := funext fun x => (h _).trans (hp (j - i) x)
  have hu := hc.existsUnique_continuousMap_lifts α (a₀ := i) (h i) hs
  have he'' : G = F := hu.unique ⟨he',hG⟩ ⟨rfl,hF⟩
  exact ⟨j-i,F,by omega,F.continuous,fun x => DFunLike.congr_fun he'' x,h⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedTracePartition

/-! The normalized weight of an orbit is the inverse of its full automorphism order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (u : Cutoff P) (R : P.Pairs) {i : Index Y} {x : Model d}

abbrev Cutoff.targets (i : Index Y) (x : Model d) :=
  {z : u.support // Nonempty (P.curve i x ⟶ P.curve u.target z.val)}

def Cutoff.link (z : u.targets i x) : P.curve i x ⟶ P.curve u.target z.val.val :=
  z.property.some

def Cutoff.sheetsEquiv (i : Index Y) (x : Model d) :
    Aut (P.curve i x) × u.targets i x ≃ P.Sheets i u.target x u.support where
  toFun v := ⟨v.2.val, v.1.hom ≫ u.link v.2⟩
  invFun a := (asIso (a.2 ≫ inv (u.link (i := i) (x := x) ⟨a.1,⟨a.2⟩⟩)), ⟨a.1,⟨a.2⟩⟩)
  left_inv v := by
    refine Prod.ext (Iso.ext ?_) rfl
    simp
  right_inv a := by simp

include R in
theorem finite_sheets (hx : x ∈ (P i).coordinates.domain) :
    Finite (P.Sheets i u.target x u.support) := by
  let _ := fibre_finite R hx u.compact u.inside
  exact Finite.of_injective _ (sheetEquiv R hx u.inside).injective

include R in
theorem finite_targets (hx : x ∈ (P i).coordinates.domain) :
    Finite (u.targets i x) := by
  let _ := finite_sheets u R hx
  exact Finite.of_injective (fun z => u.sheetsEquiv i x (1,z)) fun _ _ h =>
    congrArg Prod.snd ((u.sheetsEquiv i x).injective h)

namespace FiniteCover

variable {N : ℕ} (U : FiniteCover P N)

include R U in
theorem finite_stabilizer (hx : x ∈ (P i).coordinates.domain) :
    Finite (Aut (P.curve i x)) := by
  obtain ⟨k,a,_⟩ := U.covers i x hx
  let v := U.piece k
  let z : v.targets i x := ⟨a.1,⟨a.2⟩⟩
  let _ := finite_sheets v R hx
  exact Finite.of_injective (fun b => v.sheetsEquiv i x (b,z)) fun _ _ h =>
    congrArg Prod.fst ((v.sheetsEquiv i x).injective h)

theorem stabilizer_weight (hx : x ∈ (P i).coordinates.domain) :
    (∑ k, ∑ᶠ z : (U.normalized R k).targets i x,
        (U.normalized R k).weight z.val.val) =
      (Nat.card (Aut (P.curve i x)) : ℝ)⁻¹ := by
  classical
  let _ := finite_stabilizer R U hx
  let _ := Fintype.ofFinite (Aut (P.curve i x))
  rw [Nat.card_eq_fintype_card]
  have hp : (Fintype.card (Aut (P.curve i x)) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel₀ hp, Finset.mul_sum, ← U.partition R hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  let v := U.normalized R k
  rw [mass_sheets R v hx]
  let _ := finite_targets v R hx
  let _ := Fintype.ofFinite (v.targets i x)
  have e := finsum_eq_of_bijective (v.sheetsEquiv i x) (Equiv.bijective _)
    (f := fun w => v.weight w.2.val.val)
    (g := fun a => v.weight a.1.val) (fun _ => rfl)
  rw [← e, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp [v]

end FiniteCover

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

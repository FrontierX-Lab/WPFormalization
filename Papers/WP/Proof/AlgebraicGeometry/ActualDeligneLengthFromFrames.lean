import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroLifting

/-! The lengths of nearby divisors are forced by the same fifth-power
frame. This yields the original lists of determinant columns with no
cast on their indices and includes empty divisors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g n d k m : ℕ}
    {F : StableMarkedCurveFamily (pt K) g n} (B : Triple F)
    (A : SectionBasis F 5 d)

include A

omit [CharZero K] [IsAlgClosed K] in
theorem fifth {C : Cut F 3 k} {Q : Cut F 2 m}
    (c : Columns C B.two 5) (q : Columns Q B.three 5) :
    B.dim₂ + k = d ∧ B.dim₃ + m = d :=
  ⟨c.frame.length_eq A (Iso.refl F), q.frame.length_eq A (Iso.refl F)⟩

theorem same_length (hk : B.dim₂ + k = d) (hm : B.dim₃ + m = d)
    (C : Divisor F 3) (Q : Divisor F 2) (hr : 2 < 2 * g + n) :
    ∃ a : Data B k m, Good a.cubic ∧ Good a.quad ∧ a.cubic.eqn = C.toCut.eqn ∧
      a.quad.eqn = Q.toCut.eqn ∧
      (Apart C.toCut Q.toCut → Apart a.cubic a.quad) ∧
      ∀ {u v : ℕ} {H : Cut F 3 u} {I : Cut F 2 v},
        Apart C.toCut H → Apart C.toCut I → Apart Q.toCut H → Apart Q.toCut I → a.Allowed H I := by
  have hc := C.good hr (by decide)
  have hq := Q.good hr (by decide)
  obtain ⟨c5⟩ := hc.columns B.two (m := 5) rfl (by decide) (by decide)
  obtain ⟨c6⟩ := hc.columns B.three (m := 6) rfl (by decide) (by decide)
  obtain ⟨q5⟩ := hq.columns B.three (m := 5) rfl (by decide) (by decide)
  obtain ⟨q6⟩ := hq.columns B.four (m := 6) rfl (by decide) (by decide)
  have h := fifth B A c5 q5
  have he : k = C.count := Nat.add_left_cancel (hk.trans h.1.symm)
  have hf : m = Q.count := Nat.add_left_cancel (hm.trans h.2.symm)
  subst k m
  refine ⟨⟨C.toCut,Q.toCut,c5,c6,q5,q6⟩,hc,hq,rfl,rfl,id,?_⟩
  intro u v H I cc cq qc qq
  exact ⟨hc,hq,cc,cq,qc,qq⟩

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

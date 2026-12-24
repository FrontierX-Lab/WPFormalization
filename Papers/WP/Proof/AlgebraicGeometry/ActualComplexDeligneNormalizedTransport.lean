import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindows

/-! Parallel transport of the normalized auxiliary symbol. Its evaluation
product stays equal to one in the actual target log-line frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Normalized

variable {g n k l u v d e : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {D : Cut F 3 u} {E : Cut F 2 v}

section
variable {R : Type} [CommRing R]
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {x : Triple F} {y : Triple G} {p : Data x k l}
    {D : Cut F 3 u} {E : Cut F 2 v}
    (a : F ≅ G)

theorem along_transport {c : Cut F d k} {b : Cut F e l} {C : Cut G d k} {B : Cut G e l}
    (h : Transport c C a 1 (fun _ => 1)) (j : Transport b B a 1 (fun _ => 1)) :
    Symbol.along C B = Symbol.along c b := by
  unfold Symbol.along
  refine Finset.prod_congr rfl ?_
  intro i _
  have h₁ := h.equation
  have h₂ := j.residue i d c.eqn c.grade
  rw [Units.val_one,one_smul] at h₁
  rw [h₁, Units.val_one, one_pow, one_mul] at h₂
  exact h₂

theorem along_move (c : Cut F d k) (b : Cut F e l) :
    Symbol.along (c.move a) (b.move a) = Symbol.along c b :=
  along_transport a (c.transport a) (b.transport a)

theorem apart_move {c : Cut F d k} {b : Cut F e l} (h : Apart c b) :
    Apart (c.move a) (b.move a) :=
  ⟨(along_move a c b).symm ▸ h.left, (along_move a b c).symm ▸ h.right⟩

theorem allowed_move (h : p.Allowed D E) :
    (p.move a y h.cubic h.quad).Allowed (D.move a) (E.move a) :=
  ⟨h.cubic.move a,h.quad.move a,apart_move a h.cc,apart_move a h.cq,
    apart_move a h.qc,apart_move a h.qq⟩

end

variable (a : F ≅ G)

theorem incoming_move (h : p.Allowed D E) :
    incoming (allowed_move (y := y) a h) = incoming h := by
  apply Units.ext
  simp only [incoming, Units.val_div_eq_div_val, IsUnit.unit_spec]
  change Symbol.along (D.move a) (p.cubic.move a) / Symbol.along (E.move a) (p.cubic.move a) /
      (Symbol.along (D.move a) (p.quad.move a) / Symbol.along (E.move a) (p.quad.move a)) = _
  simp only [along_move]

theorem columns (B : Triple F) (hd : Good D) (he : Good E) :
    ∃ r : Data B u v, r.cubic = D ∧ r.quad = E := by
  obtain ⟨c5⟩ := hd.columns B.two (m := 5) rfl (by decide) (by decide)
  obtain ⟨c6⟩ := hd.columns B.three (m := 6) rfl (by decide) (by decide)
  obtain ⟨q5⟩ := he.columns B.three (m := 5) rfl (by decide) (by decide)
  obtain ⟨q6⟩ := he.columns B.four (m := 6) rfl (by decide) (by decide)
  exact ⟨⟨D,E,c5,c6,q5,q6⟩,rfl,rfl⟩

theorem auxiliary (r : Data x k l) (hd : Good D) (he : Good E) :
    ∃ b : Data x k l, HEq b.cubic D ∧ HEq b.quad E := by
  obtain ⟨b,hb,hb'⟩ := columns x hd he
  obtain ⟨rfl,rfl⟩ := Split.counts b r (Iso.refl _)
  exact ⟨b,heq_of_eq hb,heq_of_eq hb'⟩

end Normalized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

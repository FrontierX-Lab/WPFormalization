import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainPattern

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable {C D : Physical.Object g n} {m : ℕ}
attribute [local instance] PlainPiece.smooth

namespace PlainSplit
variable (A : PlainSplit C m)


variable {Z : Physical.Object g n}

theorem recover {a : A.Family D.prestable.curve} {b : A.Family Z.prestable.curve}
    (ha : A.Presents D a) (hb : A.Presents Z b)
    (h : A.pattern D a = A.pattern Z b) : Nonempty (D ⟶ Z) := by
  have h₁ (l r) : A.value a l = A.value a r ↔ A.value b l = A.value b r :=
    eq_iff_iff.mp (congrArg (fun P : A.Pattern => P.1 l r) h)
  have h₂ (l i) : A.value a l = D.prestable.marks i ↔ A.value b l = Z.prestable.marks i :=
    eq_iff_iff.mp (congrArg (fun P : A.Pattern => P.2 l i) h)
  obtain ⟨f,hf,_⟩ := ha.2.2 _ b fun l r => (h₁ l r).mp
  obtain ⟨u,hu,_⟩ := hb.2.2 _ a fun l r => (h₁ l r).mpr
  have hf₁ : f ≫ u = 𝟙 _ := A.epi ha fun j => by
    rw [← Category.assoc,hf,hu,Category.comp_id]
  have hf₂ : u ≫ f = 𝟙 _ := A.epi hb fun j => by
    rw [← Category.assoc,hu,hf,Category.comp_id]
  have hg : f ≫ Z.prestable.projection = D.prestable.projection :=
    A.epi ha fun j => by rw [← Category.assoc,hf,hb.1,ha.1]
  refine ⟨⟨⟨f,u,hf₁,hf₂⟩,hg,fun i => ?_⟩⟩
  obtain ⟨l,hl⟩ := ha.2.1 i
  change D.prestable.marks i ≫ f = _
  rw [← hl]
  unfold value
  rw [Category.assoc,hf]
  exact (h₂ l i).mp hl

theorem finite_patterns : Finite A.Pattern := by
  let _ : Finite A.Labels := inferInstanceAs (Finite (Σ j, Fin (A.piece j).marks))
  unfold Pattern
  infer_instance

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

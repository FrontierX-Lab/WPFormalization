import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainIdentify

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

variable (B : PlainSplit D m)
local notation "J₀" => Fin (m + 1)
local notation "C₀" j:max => (PlainPiece.model (PlainSplit.piece A j))
local notation "C₁" j:max => (PlainPiece.model (PlainSplit.piece B j))

theorem transfer (hb : B.Presents D B.original)
    (u : ∀ j, (C₀ j).prestable.curve ≅ (C₁ j).prestable.curve)
    (hu : ∀ j, (u j).hom ≫ (C₁ j).prestable.projection = (C₀ j).prestable.projection)
    (ht : ∀ j t, ∃ s, (C₀ j).prestable.marks s ≫ (u j).hom = (C₁ j).prestable.marks t) :
    ∃ a, A.Presents D a := by
  let a : A.Family D.prestable.curve := fun j => (u j).hom ≫ B.original j
  choose r hr using ht
  let R : B.Labels → A.Labels := fun l => ⟨l.1,r l.1 l.2⟩
  have hv (l : B.Labels) : A.value a (R l) = B.value B.original l := by
    simp only [value,R,a,← Category.assoc,hr]
  refine ⟨a,fun j => ?_,fun i => ?_,fun Y b h => ?_⟩
  · unfold a
    rw [Category.assoc,hb.1,hu]
  · obtain ⟨l,hl⟩ := hb.2.1 i
    exact ⟨R l,(hv l).trans hl⟩
  let c : B.Family Y := fun j => (u j).inv ≫ b j
  have hc (l : B.Labels) : B.value c l = A.value b (R l) := by
    change (C₁ l.1).prestable.marks l.2 ≫ (u l.1).inv ≫ b l.1 = _
    rw [← hr,Category.assoc,Iso.hom_inv_id_assoc]
    rfl
  have hd (l r : B.Labels) (hl : B.value B.original l = B.value B.original r) :
      B.value c l = B.value c r := by
    rw [hc,hc]
    apply h
    rw [hv,hv,hl]
  obtain ⟨f,hf,hf'⟩ := hb.2.2 _ c hd
  refine ⟨f,fun j => ?_,fun g hg => hf' g fun j => ?_⟩
  · unfold a
    rw [Category.assoc,hf]
    exact (u j).hom_inv_id_assoc _
  apply (cancel_epi (u j).hom).mp
  rw [← Category.assoc,show (u j).hom ≫ c j = b j from (u j).hom_inv_id_assoc _]
  exact hg j

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

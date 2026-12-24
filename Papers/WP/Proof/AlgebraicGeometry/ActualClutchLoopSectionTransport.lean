import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopSectionRead

/-! Exactness of the difference of the two actual branch residues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)

theorem difference_onto (f l : B →ₐ[K] K) (h : f ≠ l) (k' : K) :
    ∃ x : B, f x - l x = k' := by
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp h
  refine ⟨algebraMap K B (k' / (f y - l y)) * y,?_⟩
  rw [map_mul,map_mul,f.commutes,l.commutes,← mul_sub]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hy)

theorem transport {A C E : Type} [Zero E]
    (f l : B →ₐ[K] K) (h : f ≠ l) (u : A → C) (v : C → E)
    (x : A → f.equalizer l) (y : C → B) (w : E → K)
    (hx : Function.Bijective x) (hy : Function.Bijective y) (hw : Function.Bijective w)
    (hu : ∀ a, y (u a) = (x a).val) (hv : ∀ b, w (v b) = f (y b) - l (y b)) (hz : w 0 = 0) :
    Function.Injective u ∧ Function.Exact u v ∧ Function.Surjective v := by
  refine ⟨?_,?_,?_⟩
  · intro a b he
    apply hx.injective
    apply Subtype.ext
    rw [← hu,← hu,he]
  · intro b
    rw [← hw.injective.eq_iff,hv,hz,sub_eq_zero]
    constructor
    · intro hb
      obtain ⟨a,ha⟩ := hx.surjective ⟨y b,hb⟩
      exact ⟨a,hy.injective ((hu a).trans (congrArg Subtype.val ha))⟩
    rintro ⟨a,rfl⟩
    rw [hu]
    exact (x a).property
  intro c
  obtain ⟨b,hb⟩ := difference_onto f l h (w c)
  obtain ⟨a,rfl⟩ := hy.surjective b
  exact ⟨a,hw.injective ((hv a).trans hb)⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

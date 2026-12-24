import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetRetraction

/-! Constructing the residual curve by pulling back the attaching section. -/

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


open Detach

variable {S X Y Z W A : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    {c : Z ⟶ W} {v : X ⟶ A} {l : A ⟶ W}

theorem restricted_surjective [IsClosedImmersion l] [Surjective c] (hv : v ≫ l = i ≫ c)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (h : IsPullback (a ≫ v) b l (j ≫ c)) : Surjective v := by
  constructor
  intro x
  obtain ⟨z,hz⟩ := c.surjective (l x)
  have he : z ∈ Set.range i ∪ Set.range j := hc.symm ▸ Set.mem_univ z
  have hinj : Function.Injective l := l.isClosedEmbedding.injective
  rcases he with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨t,hinj ((congrArg (fun f => f t) hv).trans hz)⟩
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback h x t hz.symm
  exact ⟨a w,hw⟩

theorem side [IsAffine S] [W.IsSeparated] [IsProper q] [Surjective c]
    (hb : b ≫ q = 𝟙 _) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (f : W ⟶ Y) (hf : (j ≫ c) ≫ f = 𝟙 _) (hf' : (i ≫ c) ≫ f = p ≫ b) :
    ∃ (U : Scheme.{0}) (v : X ⟶ U) (l : U ⟶ W),
      IsClosedImmersion l ∧ LocallyOfFinitePresentation l ∧ IsClosedImmersion (j ≫ c) ∧
      v ≫ l = i ≫ c ∧ IsPullback (a ≫ v) b l (j ≫ c) ∧
      Set.range l ∪ Set.range (j ≫ c) = Set.univ ∧ Surjective v := by
  let _ : IsClosedImmersion (b ≫ q) := by rw [hb]; infer_instance
  let _ : IsClosedImmersion b := IsClosedImmersion.of_comp b q
  let _ : IsClosedImmersion ((j ≫ c) ≫ f) := by rw [hf]; infer_instance
  let _ := section_lfp hb
  let v := pullback.lift (i ≫ c) p hf'
  let l := pullback.fst f b
  have hv : v ≫ l = i ≫ c := pullback.lift_fst _ _ _
  obtain ⟨d,_,hd⟩ := square hf b
  have e : a ≫ v = d := by
    apply (cancel_mono l).mp
    rw [Category.assoc,hv,← Category.assoc,h.w,Category.assoc]
    exact hd.w.symm
  rw [← e] at hd
  refine ⟨_,v,l,inferInstance,inferInstance,IsClosedImmersion.of_comp _ f,
    hv,hd,?_,restricted_surjective hv hc hd⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z,rfl⟩ := c.surjective x
  have hz : z ∈ Set.range i ∪ Set.range j := hc.symm ▸ Set.mem_univ z
  rcases hz with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact Or.inl ⟨v t,congrArg (fun f => f t) hv⟩
  exact Or.inr ⟨t,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

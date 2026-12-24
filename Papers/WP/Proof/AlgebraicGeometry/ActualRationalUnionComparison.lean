import Papers.WP.Proof.AlgebraicGeometry.ActualRationalParameterSeparated

/-! Scheme gluing for monomorphic open charts of the original rational stable stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

variable {J : Type}

theorem open_of_covers (f : S ⟶ T) [Mono f]
    (W : J → Scheme.{0}) (a : ∀ i, W i ⟶ S)
    (h : ∀ i, IsOpenImmersion (a i ≫ f))
    (hc : ∀ x : S, ∃ i y, a i y = x) :
    IsOpenImmersion f ∧ Set.range f = ⋃ i, Set.range (a i ≫ f) := by
  have ho (i : J) : IsOpenImmersion (a i) := by
    have hp : IsPullback (𝟙 _) (a i) (a i ≫ f) f := by
      apply IsPullback.mk' (Category.id_comp _)
      · intro X b c hb _
        rwa [Category.comp_id, Category.comp_id] at hb
      intro X b c he
      exact ⟨b, Category.comp_id _, (cancel_mono f).mp ((Category.assoc _ _ _).trans he)⟩
    exact MorphismProperty.of_isPullback hp (h i)
  let V : S.OpenCover := .mkOfCovers J W a hc ho
  have : Etale f := by
    apply IsZariskiLocalAtSource.of_openCover (P := @Etale) V
    intro i
    have := h i
    exact inferInstanceAs (Etale (a i ≫ f))
  refine ⟨IsOpenImmersion.of_flat_of_mono _, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, y, rfl⟩ := hc x
    exact Set.mem_iUnion.mpr ⟨i, y, rfl⟩
  · intro x hx
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨a i y, rfl⟩

namespace Union

variable {Y : J → Model n} (U : Union Y A)
    (q : T ⟶ ground) (D : StableMarkedCurveFamily T 0 n)
    {P : Over (pullback q A.ground)}
    (e : (actualStableChartComparison q A.ground D A.family).obj.RepresentableBy P)
    (Z : ∀ i, Over (pullback q (Y i).ground))
    (d : ∀ i, (actualStableChartComparison q (Y i).ground D (Y i).family).obj.RepresentableBy (Z i))

local notation "L" => P.hom ≫ pullback.fst q A.ground
local notation "R" => P.hom ≫ pullback.snd q A.ground

include U e d in
theorem chart_cover [Mono P.hom] :
    ∃ a : ∀ i, (Z i).left ⟶ P.left,
      (∀ i, a i ≫ L = (Z i).hom ≫ pullback.fst q (Y i).ground) ∧
      ∀ x : P.left, ∃ i y, a i y = x := by
  have hm := U.projection_mono q D e
  let l (i : J) := (Z i).hom ≫ pullback.fst q (Y i).ground
  let r (i : J) := (Z i).hom ≫ pullback.snd q (Y i).ground
  have ex (i : J) : ∃ a : (Z i).left ⟶ P.left, a ≫ L = l i := by
    obtain ⟨hc, hi⟩ := (comparison_iff _ _ _ _ (d i) (l i) (r i)).mpr
      ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
    have hu := U.lift i (r i)
    obtain ⟨u, h, _⟩ := (comparison_iff _ _ _ _ e (l i) (r i ≫ U.inc i)).mp
      ⟨hc.trans hu.comm, ⟨hi.some ≫ hu.arrow.some⟩⟩
    exact ⟨u, h⟩
  choose a ha using ex
  refine ⟨a, ha, ?_⟩
  intro x
  let V : P.left.OpenCover := U.opens.pullback₁ (R)
  let i := V.idx x
  obtain ⟨y, hy⟩ := V.covers x
  let b := pullback.fst (R) (U.inc i)
  let c := pullback.snd (R) (U.inc i)
  have ht : b ≫ R = c ≫ U.inc i := pullback.condition
  have h := (comparison_iff _ _ _ _ e (b ≫ L) (b ≫ R)).mpr ⟨b, rfl, rfl⟩
  rw [ht] at h
  have hu := U.lift i c
  obtain ⟨k, hk, _⟩ := (comparison_iff _ _ _ _ (d i) (b ≫ L) c).mp
    ⟨h.1.trans hu.comm.symm, ⟨h.2.some ≫ inv hu.arrow.some⟩⟩
  have hw : k ≫ a i = b := (cancel_mono (L)).mp (by rw [Category.assoc, ha]; exact hk)
  exact ⟨i, k y, (congrArg (fun u => u y) hw).trans hy⟩

include U e d in
theorem projection_open [Mono P.hom]
    (h : ∀ i, IsOpenImmersion ((Z i).hom ≫ pullback.fst q (Y i).ground)) :
    IsOpenImmersion (L) ∧
      Set.range (L) = ⋃ i, Set.range ((Z i).hom ≫ pullback.fst q (Y i).ground) := by
  have hm := U.projection_mono q D e
  obtain ⟨a, ha, hc⟩ := U.chart_cover q D e Z d
  obtain ⟨ho, he⟩ := open_of_covers (L) (fun i => (Z i).left) a
    (fun i => by rw [ha]; exact h i) hc
  simp only [ha] at he
  exact ⟨ho, he⟩

end Union

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing

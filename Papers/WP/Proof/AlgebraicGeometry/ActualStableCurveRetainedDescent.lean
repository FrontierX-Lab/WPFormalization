import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainedHom
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyArrowDescent

/-! Full faithfulness of the retained point descends from universal-curve
equivalences over separated test schemes, including on nonseparated bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

private abbrev T := retainPoint h
private abbrev Q := forgetPoint h

variable (HE : ∀ Y : M g 0, [Y.base.IsSeparated] →
    (universalPointFunctor h Y).IsEquivalence)
    {F G : M g 1}

include HE in
private theorem separated_target [G.base.IsSeparated] :
    Function.Bijective (fun a : F ⟶ G => (T h).map a) := by
  let _ : ((Q h).obj G).base.IsSeparated := inferInstanceAs G.base.IsSeparated
  exact retainPoint_bijective_of_universal h (HE _)

include HE in
private theorem separated_source [F.base.IsSeparated] :
    Function.Bijective (fun a : F ⟶ G => (T h).map a) := by
  constructor
  · intro a b he
    have hbase : a.baseMap = b.baseMap := congrArg (fun k => k.val.baseMap) he
    let Z := G.pull a.baseMap
    let k := G.pullMap a.baseMap
    let _ : Z.base.IsSeparated := inferInstanceAs F.base.IsSeparated
    obtain ⟨i,⟨hi,hi'⟩,_⟩ := lift_unique a k (𝟙 F.base) (Category.id_comp _)
    obtain ⟨j,⟨hj,hj'⟩,_⟩ := lift_unique b k (𝟙 F.base) ((Category.id_comp _).trans hbase)
    obtain ⟨_,_,uniq⟩ := StableCurveWithSection.lift_unique ((T h).map a) ((T h).map k)
      (𝟙 F.base) (Category.id_comp _)
    have he' : (T h).map i = (T h).map j := by
      apply (uniq _ ⟨hi, ((T h).map_comp i k).symm.trans (congrArg (T h).map hi')⟩).trans
      exact (uniq _ ⟨hj, ((T h).map_comp j k).symm.trans
        ((congrArg (T h).map hj').trans he.symm)⟩).symm
    have hij : i = j := (separated_target h HE (G := Z)).1 he'
    exact hi'.symm.trans ((congrArg (· ≫ k) hij).trans hj')
  · intro a
    let u : F.base ⟶ G.base := a.val.baseMap
    let Z := G.pull u
    let k := G.pullMap u
    let _ : Z.base.IsSeparated := inferInstanceAs F.base.IsSeparated
    obtain ⟨b,⟨_,hb⟩,_⟩ := StableCurveWithSection.lift_unique a ((T h).map k) (𝟙 F.base)
      (Category.id_comp _)
    obtain ⟨i,hi⟩ := (separated_target h HE (F := F) (G := Z)).2 b
    exact ⟨i ≫ k, ((T h).map_comp i k).trans ((congrArg (· ≫ (T h).map k) hi).trans hb)⟩

private theorem affine_separated (B : Scheme.{0}) (i : (affineBasis B).I₀) :
    ((affineBasis B).X i).IsSeparated := by
  let j : B.affineOpens := i
  exact inferInstanceAs (Spec Γ(B, j.val)).IsSeparated

include HE in
private theorem all_injective :
    Function.Injective (fun a : F ⟶ G => (T h).map a) := by
  intro a b hab
  let D := affineBasis F.base
  let _ (i : D.I₀) : IsLocallyNoetherian (D.X i) :=
    LocallyOfFiniteType.isLocallyNoetherian (D.f i)
  apply arrow_ext_of_openCover D (fun i => F.pull (D.f i)) (fun i => F.pullMap (D.f i))
    (fun i => rfl) (fun i => by rw [eqToHom_refl,Category.id_comp]; rfl)
  intro i
  let _ : (F.pull (D.f i)).base.IsSeparated := affine_separated _ i
  apply (separated_source h HE).1
  exact ((T h).map_comp _ _).trans ((congrArg ((T h).map (F.pullMap (D.f i)) ≫ ·) hab).trans
    ((T h).map_comp _ _).symm)

set_option maxHeartbeats 2200000 in
-- The two comparisons are glued on the source and its contracted family separately.
include HE in
/-- All Cartesian arrows into an arbitrary target can be lifted uniquely.
No separation hypothesis is imposed on either of the two bases. -/
theorem retainPoint_bijective_of_separatedUniversal :
    Function.Bijective (fun a : F ⟶ G => (T h).map a) := by
  refine ⟨all_injective h HE,?_⟩
  intro a
  let D := affineBasis F.base
  let _ (i : D.I₀) : IsLocallyNoetherian (D.X i) :=
    LocallyOfFiniteType.isLocallyNoetherian (D.f i)
  let _ (i : D.I₀) : (F.pull (D.f i)).base.IsSeparated := affine_separated _ i
  let r (i : D.I₀) := F.pullMap (D.f i)
  have H (i : D.I₀) : ∃ k : F.pull (D.f i) ⟶ G, (T h).map k = (T h).map (r i) ≫ a :=
    (separated_source h HE).2 _
  choose k hk using H
  have hb (i : D.I₀) : (k i).baseMap = D.f i ≫ a.val.baseMap :=
    congrArg (fun f => f.val.baseMap) (hk i)
  have ha {i j : D.I₀} (w : F.pull (D.f i) ⟶ F.pull (D.f j)) (hw : w ≫ r j = r i) :
      w ≫ k j = k i := by
    apply all_injective h HE
    change (T h).map (w ≫ k j) = (T h).map (k i)
    rw [Functor.map_comp,hk,hk,← Category.assoc,← Functor.map_comp,hw]
  obtain ⟨b,_,he⟩ := glue_arrows D a.val.baseMap k hb ha
  refine ⟨b,Subtype.ext ?_⟩
  apply arrow_ext_of_openCover (X := (Q h).obj F) (Y := (Q h).obj G) D
    (fun i => (Q h).obj (F.pull (D.f i)))
    (fun i => (Q h).map (r i)) (fun i => rfl)
    (fun i => by rw [eqToHom_refl,Category.id_comp]; rfl)
  intro i
  have h' : (T h).map (r i) ≫ (T h).map b = (T h).map (r i) ≫ a :=
    ((T h).map_comp (r i) b).symm.trans ((congrArg (T h).map (he i)).trans (hk i))
  exact congrArg Subtype.val h'

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves

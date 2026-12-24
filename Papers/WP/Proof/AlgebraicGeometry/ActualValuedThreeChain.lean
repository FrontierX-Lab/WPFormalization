import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreeStep

/-! Three special points on every component persist along a marked chain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R K I : Type} [CommRing R] [Algebra ℂ R] [Field K] {S T : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

set_option maxHeartbeats 1400000 in
-- Keep the final projection separate to respect associativity during induction.
private theorem marked_chain_aux {p : S ⟶ B} {f : T ⟶ S}
    {t : I → (B ⟶ S)} {w : I → (B ⟶ T)} (h : MarkedChain p f t w) (φ : R →+* K)
    (y : k ⟶ B) (hy : y = Spec.map (CommRingCat.ofHom φ)) {q : T ⟶ B} (hq : q = f ≫ p)
    (a : I → (k ⟶ pullback p y)) (ha : ∀ i, a i ≫ pullback.fst p y = y ≫ t i)
    (ha' : ∀ i, a i ≫ pullback.snd p y = 𝟙 _)
    (b : I → (k ⟶ pullback q y)) (hb : ∀ i, b i ≫ pullback.fst q y = y ≫ w i)
    (hb' : ∀ i, b i ≫ pullback.snd q y = 𝟙 _)
    (ht : Triples.All (fun i => a i o)) : Triples.All (fun i => b i o) := by
  subst hy
  induction h with
  | refl p t =>
    rw [Category.id_comp] at hq
    subst q
    have he : a = b := funext fun i => pullback.hom_ext ((ha i).trans (hb i).symm)
      ((ha' i).trans (hb' i).symm)
    exact he ▸ ht
  | @step S T p _ s F d hd hm D g t w v hw pair rest ih =>
    let y := Spec.map (CommRingCat.ofHom φ)
    let l := D.down ≫ p
    let r := pullback.fst p y
    let x := pullback.snd p y
    have hr : IsPullback r x p y := IsPullback.of_hasPullback _ _
    have hs : IsPullback (pullback.fst l y) (pullback.snd l y) (D.down ≫ p) y :=
      IsPullback.of_hasPullback _ _
    let u := hr.lift (pullback.fst l y ≫ D.down) (pullback.snd l y) (by
      rw [Category.assoc]
      exact hs.w)
    have hu : IsPullback (pullback.fst l y) u D.down r := hs.of_bot' hr
    have hu' : u ≫ x = pullback.snd l y := hr.lift_snd _ _ _
    have he (i : I) : (y ≫ w i) ≫ l = 𝟙 _ ≫ y := by
      rw [Category.assoc, show l = D.down ≫ p from rfl, ← Category.assoc (w i),
        hw, ← Category.assoc, ← ha, Category.assoc, pullback.condition, ← Category.assoc, ha']
    let c (i : I) := pullback.lift (y ≫ w i) (𝟙 _) (he i)
    have hc (i : I) : c i ≫ pullback.fst l y = y ≫ w i := pullback.lift_fst _ _ _
    have hc' (i : I) : c i ≫ pullback.snd l y = 𝟙 _ := pullback.lift_snd _ _ _
    have ht' := Triples.step F d D φ hr hu pair a (by intro i; rw [hw]; exact ha i)
      ha' c hc (by intro i; rw [hu']; exact hc' i) ht
    rw [Category.assoc] at hq
    exact ih hq c hc hc' b hb hb' ht'

theorem MarkedChain.three {p : S ⟶ B} {f : T ⟶ S}
    {t : I → (B ⟶ S)} {w : I → (B ⟶ T)} (h : MarkedChain p f t w) (y : k ⟶ B)
    (a : I → (k ⟶ pullback p y)) (ha : ∀ i, a i ≫ pullback.fst p y = y ≫ t i)
    (ha' : ∀ i, a i ≫ pullback.snd p y = 𝟙 _)
    (b : I → (k ⟶ pullback (f ≫ p) y))
    (hb : ∀ i, b i ≫ pullback.fst (f ≫ p) y = y ≫ w i)
    (hb' : ∀ i, b i ≫ pullback.snd (f ≫ p) y = 𝟙 _)
    (ht : Triples.All (fun i => a i o)) : Triples.All (fun i => b i o) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective y
  exact marked_chain_aux h φ.hom y hφ.symm rfl a ha ha' b hb hb' ht

end WP.AlgebraicGeometry.MarkedCurves.SepTree

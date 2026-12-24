import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoSpreading

/-! Extend an isomorphism constrained by a morphism to a fixed scheme.
Properness handles the compatibility on a neighborhood of the entire fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T V X Y : Scheme.{0}}

private theorem pullback_agreement (p : X ⟶ S) (v : T ⟶ S) (w : V ⟶ T)
    (z : V ⟶ S) (hw : w ≫ v = z) (f g : pullback p v ⟶ Y)
    (he : markedCartesianRestriction p v w z hw ≫ f =
      markedCartesianRestriction p v w z hw ≫ g) :
    pullback.fst (pullback.snd p v) w ≫ f = pullback.fst (pullback.snd p v) w ≫ g := by
  subst z
  let d := (iteratedPullbackIso p v w).hom
  have hd : d ≫ markedCartesianRestriction p v w (w ≫ v) rfl =
      pullback.fst (pullback.snd p v) w := by
    apply pullback.hom_ext
    · rw [Category.assoc, markedCartesianRestriction_fst]
      exact iteratedPullbackIso_fst p v w
    · rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd, ← Category.assoc,
        pullback.condition]
      exact congrArg (· ≫ w) (iteratedPullbackIso_snd p v w)
  rw [← hd, Category.assoc, he, Category.assoc]

variable {g n : ℕ} (F G : StableMarkedCurveFamily S g n)
  (c : F.prestable.curve ⟶ Y) (d : G.prestable.curve ⟶ Y)

local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection

/-- Isomorphism of the actual families with prescribed comparison of their total maps. -/
def actualMarkedIsoWithMap (v : T ⟶ S) : Prop :=
  ∃ a : cartesianStableFamily F v ⟶ cartesianStableFamily G v,
    a.iso.hom ≫ pullback.fst q v ≫ d = pullback.fst p v ≫ c

private theorem spread_on_test (v : T ⟶ S) (a : cartesianStableFamily F v ⟶
    cartesianStableFamily G v) (W : T.Opens)
    (h : ∀ {Z : Scheme.{0}} (b : Z ⟶ pullback p v), Set.range (b ≫ pullback.snd p v) ⊆ W →
      b ≫ a.iso.hom ≫ pullback.fst q v ≫ d = b ≫ pullback.fst p v ≫ c)
    (w : V ⟶ T) (z : V ⟶ S) (hw : w ≫ v = z) (hr : Set.range w ⊆ W) :
    actualMarkedIsoWithMap F G c d z := by
  let l : Over.mk z ⟶ Over.mk v := Over.homMk w hw
  let b : cartesianStableFamily F z ⟶ cartesianStableFamily G z :=
    (actualStableMarkedIsomorphismFppfSheaf F G).obj.map l.op a
  have he : b.iso.hom ≫ pullback.fst q z =
      markedCartesianRestriction p v w z hw ≫ a.iso.hom ≫ pullback.fst q v :=
    actualMarkedIso_restrict_projection F G v w z hw a
  have hs : Set.range (markedCartesianRestriction p v w z hw ≫ pullback.snd p v) ⊆ W := by
    rw [markedCartesianRestriction, pullback.lift_snd]
    rintro _ ⟨x, rfl⟩
    exact hr ⟨pullback.snd p z x, rfl⟩
  refine ⟨b, ?_⟩
  rw [← Category.assoc, he, Category.assoc, Category.assoc, h _ hs,
    markedCartesianRestriction_fst_assoc]

/-- An isomorphism over the local ring respecting fixed total maps spreads
to a neighborhood, and can be used over every test in that neighborhood. -/
theorem actualMarkedIsoWithMap_spread [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (hRange : 2 < 2 * g + n) (x : S)
    (ha : actualMarkedIsoWithMap F G c d (S.fromSpecStalk x)) :
    ∃ U : S.Opens, x ∈ U ∧ ∀ {Z : Scheme.{0}} (t : Z ⟶ S),
      Set.range t ⊆ U → actualMarkedIsoWithMap F G c d t := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨U, hx, b, hb⟩ := actualMarkedIso_spread F G s hRange x a
  let w := U.fromSpecStalkOfMem x hx
  have hw : w ≫ U.ι = S.fromSpecStalk x := U.fromSpecStalkOfMem_ι x hx
  have hr : a.iso.hom ≫ pullback.fst q (S.fromSpecStalk x) =
      markedCartesianRestriction p U.ι w (S.fromSpecStalk x) hw ≫ b.iso.hom ≫
        pullback.fst q U.ι := by
    rw [← hb]
    exact actualMarkedIso_restrict_projection F G U.ι w (S.fromSpecStalk x) hw b
  let f := b.iso.hom ≫ pullback.fst q U.ι ≫ d
  let k := pullback.fst p U.ι ≫ c
  have he : pullback.fst (pullback.snd p U.ι) w ≫ f =
      pullback.fst (pullback.snd p U.ι) w ≫ k := by
    apply pullback_agreement p U.ι w _ hw
    dsimp only [f, k]
    rw [markedCartesianRestriction_fst_assoc, ← ha, ← Category.assoc a.iso.hom, hr,
      Category.assoc, Category.assoc]
  let _ : IsProper p := F.prestable.proper
  let _ : IsLocallyNoetherian (pullback p U.ι) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd p U.ι)
  obtain ⟨W, hxW, hW⟩ := actualAgreement_spread (pullback.snd p U.ι) f k
    U.ι ⟨x,hx⟩ w hw he
  refine ⟨(W.ι ≫ U.ι).opensRange, ⟨⟨⟨x,hx⟩,hxW⟩, rfl⟩, ?_⟩
  intro Z t ht
  let i := IsOpenImmersion.lift (W.ι ≫ U.ι) t ht
  exact spread_on_test F G c d U.ι b W hW (i ≫ W.ι) t
    ((Category.assoc _ _ _).trans (IsOpenImmersion.lift_fac _ _ _))
    (by rintro _ ⟨z, rfl⟩; exact (i z).property)

end WP.AlgebraicGeometry.MarkedCurves

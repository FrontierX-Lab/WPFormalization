import Papers.WP.Proof.Local.FullSupportStabilizer.LineChains

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FullSupportStabilizer
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1

/-- A surjective line parameterization lifts finite intersection chains
WITHOUT any injectivity assumption. Repeated line indices are retained. -/
theorem indexed_lineChain_iff {I X : Type*} (f : I → Set X) (hne : ∀ i, (f i).Nonempty) (i j : I) :
    Relation.ReflTransGen (fun A B : Set X => A ∈ range f ∧ B ∈ range f ∧ (A ∩ B).Nonempty)
      (f i) (f j) ↔ Relation.ReflTransGen (fun a b : I => (f a ∩ f b).Nonempty) i j := by
  constructor
  · intro h
    have lift : ∀ A B, Relation.ReflTransGen
        (fun A B : Set X => A ∈ range f ∧ B ∈ range f ∧ (A ∩ B).Nonempty) A B →
        ∀ a b : I, f a = A → f b = B →
          Relation.ReflTransGen (fun a b : I => (f a ∩ f b).Nonempty) a b := by
      intro A B hab
      induction hab with
      | refl =>
        intro a b ha hb
        apply Relation.ReflTransGen.single
        rw [ha.trans hb.symm,inter_self]
        exact hne b
      | @tail B C hAB hBC ih =>
        intro a c ha hc
        obtain ⟨b,hb⟩ := hBC.1
        exact (ih a b ha hb).tail (by simpa only [hb,hc] using hBC.2.2)
    exact lift _ _ h i j rfl rfl
  · intro h
    exact Relation.ReflTransGen.lift f
      (fun a b hab => ⟨mem_range_self a,mem_range_self b,hab⟩) i j h

abbrev NativeLineIndex (Delta : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Delta)) :=
  {c : Classes.Primitive Delta // c ∈ F} × Delta

def nativeLineAt (Delta : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Delta))
    (i : NativeLineIndex Delta F) : Set ℍ := axisLift Delta i.1.val i.2

theorem nativeLineAt_range (Delta : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Delta)) :
    range (nativeLineAt Delta F) = liftLines Delta F := by
  ext L
  constructor
  · rintro ⟨⟨c,g⟩,rfl⟩
    exact ⟨c.val,c.property,g,rfl⟩
  · rintro ⟨c,hc,g,rfl⟩
    exact ⟨(⟨c,hc⟩,g),rfl⟩

theorem nativeLineAt_nonempty (Delta : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Delta))
    (i : NativeLineIndex Delta F) : (nativeLineAt Delta F i).Nonempty :=
  ⟨i.2 • (Classes.representative Delta i.1.val).axis 0,(mem_axisLift Delta _ _ _).mpr ⟨0,rfl⟩⟩

theorem nativeLineAt_deck_mul (Delta : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Delta))
    (i : NativeLineIndex Delta F) (g : Delta) :
    nativeLineAt Delta F (i.1,g*i.2) = (fun z : ℍ => g • z) '' nativeLineAt Delta F i := by
  simp only [nativeLineAt,axisLift,image_image,mul_smul]

theorem nativeLineIndex_countable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (F : Finset (Classes.Primitive l.group)) : Countable (NativeLineIndex l.group F) := by
  let : Countable l.group := Countable.of_equiv (Deck Gamma) l.equivalence.symm.toEquiv
  infer_instance

/-- Complete literal full-support criterion as finite paths over the ACTUAL
countable pair (original primitive class label, translating deck element).
The path-index multiplicities are NOT substituted for a factorial measure. -/
theorem native_hull_eq_core_iff_indexedChains (Gamma : SurfaceGroup)
    (l : SL2Lift (Deck Gamma)) (F : Finset (Classes.Primitive l.group))
    (i : NativeLineIndex l.group F) {x : ℍ} (hx : x ∈ nativeLineAt l.group F i)
    (hInt : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty) :
    WP.External.ShortSupportingPieceGeometry.closedGeodesicHull
        (connectedComponentIn (upstairsCut l.group F) x) = CoreCover.coreDomain Gamma.val.group ↔
      ∀ g : l.group, Relation.ReflTransGen
        (fun a b : NativeLineIndex l.group F =>
          (nativeLineAt l.group F a ∩ nativeLineAt l.group F b).Nonempty) i (i.1,g*i.2) := by
  have hi : nativeLineAt l.group F i ∈ liftLines l.group F :=
    nativeLineAt_range l.group F ▸ mem_range_self i
  rw [native_hull_eq_core_iff_all_lineChains Gamma l F hi hx hInt]
  apply forall_congr'
  intro g
  rw [← nativeLineAt_deck_mul l.group F i g]
  simpa only [nativeLineAt_range] using
    (indexed_lineChain_iff (nativeLineAt l.group F) (nativeLineAt_nonempty l.group F) i (i.1,g*i.2))

end WP.V5.Local.FullSupportStabilizer

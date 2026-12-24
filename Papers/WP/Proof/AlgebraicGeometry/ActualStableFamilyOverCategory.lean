import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction

/-! Stable marked families over varying locally Noetherian schemes.
The arrows keep the Cartesian square on the actual total spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An object of the total category over locally Noetherian test schemes. -/
structure StableMarkedFamilyOver (U : Scheme.{0}) (g n : ℕ) where
  base : Scheme.{0}
  noetherian : IsLocallyNoetherian base
  ground : base ⟶ U
  family : StableMarkedCurveFamily base g n

attribute [instance] StableMarkedFamilyOver.noetherian

namespace StableMarkedFamilyOver

variable {U : Scheme.{0}} {g n : ℕ}

/-- A Cartesian morphism of the original families, including the ordered sections. -/
structure Arrow (F G : StableMarkedFamilyOver U g n) where
  baseMap : F.base ⟶ G.base
  totalMap : F.family.prestable.curve ⟶ G.family.prestable.curve
  ground_eq : baseMap ≫ G.ground = F.ground
  square : IsPullback totalMap F.family.prestable.projection G.family.prestable.projection baseMap
  marks : ∀ j, F.family.prestable.marks j ≫ totalMap = baseMap ≫ G.family.prestable.marks j

variable {F G H : StableMarkedFamilyOver U g n}

theorem Arrow.ext {a b : Arrow F G} (h : a.baseMap = b.baseMap) (e : a.totalMap = b.totalMap) :
    a = b := by
  cases a
  cases b
  simp only [Arrow.mk.injEq]
  exact ⟨h, e⟩

private def ident (F : StableMarkedFamilyOver U g n) : Arrow F F where
  baseMap := 𝟙 _
  totalMap := 𝟙 _
  ground_eq := Category.id_comp _
  square := IsPullback.of_horiz_isIso ⟨by simp⟩
  marks _ := by simp

private def paste (a : Arrow F G) (b : Arrow G H) : Arrow F H where
  baseMap := a.baseMap ≫ b.baseMap
  totalMap := a.totalMap ≫ b.totalMap
  ground_eq := by rw [Category.assoc, b.ground_eq, a.ground_eq]
  square := a.square.paste_horiz b.square
  marks j := by rw [← Category.assoc, a.marks, Category.assoc, b.marks, Category.assoc]

/-- Composition is pasting of the two original squares. -/
@[instance_reducible]
def familyCategory (U : Scheme.{0}) (g n : ℕ) : Category (StableMarkedFamilyOver U g n) where
  Hom := Arrow
  id := ident
  comp := paste
  id_comp a := Arrow.ext (Category.id_comp a.baseMap) (Category.id_comp a.totalMap)
  comp_id a := Arrow.ext (Category.comp_id a.baseMap) (Category.comp_id a.totalMap)
  assoc a b c := Arrow.ext (Category.assoc a.baseMap b.baseMap c.baseMap)
    (Category.assoc a.totalMap b.totalMap c.totalMap)

attribute [instance] familyCategory

/-- Forget the curve and keep its base. -/
def baseFunctor (U : Scheme.{0}) (g n : ℕ) : StableMarkedFamilyOver U g n ⥤ Scheme.{0} where
  obj F := F.base
  map a := a.baseMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The total space with the morphism given by the top edge. -/
def curveFunctor (U : Scheme.{0}) (g n : ℕ) : StableMarkedFamilyOver U g n ⥤ Scheme.{0} where
  obj F := F.family.prestable.curve
  map a := a.totalMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original projection over all the test schemes. -/
def projection (U : Scheme.{0}) (g n : ℕ) : curveFunctor U g n ⟶ baseFunctor U g n where
  app F := F.family.prestable.projection
  naturality {_ _} a := a.square.w

/-- Each ordered section is natural even over nonflat arrows. -/
def marking (U : Scheme.{0}) (g : ℕ) {n : ℕ} (j : Fin n) :
    baseFunctor U g n ⟶ curveFunctor U g n where
  app F := F.family.prestable.marks j
  naturality {_ _} a := (a.marks j).symm

theorem marking_projection (U : Scheme.{0}) (g : ℕ) {n : ℕ} (j : Fin n) :
    marking U g j ≫ projection U g n = 𝟙 (baseFunctor U g n) := by
  apply NatTrans.ext
  funext F
  exact F.family.prestable.section_eq j

set_option maxHeartbeats 1600000 in
-- The factorization is obtained in schemes and is itself Cartesian by cancellation.
/-- Any factorization of the base map through a Cartesian arrow lifts uniquely
to a factorization in the total category of marked families. -/
theorem lift_unique (a : F ⟶ H) (b : G ⟶ H) (u : F.base ⟶ G.base)
    (hu : u ≫ b.baseMap = a.baseMap) :
    ∃! f : F ⟶ G, f.baseMap = u ∧ f ≫ b = a := by
  let p := F.family.prestable.projection
  let q := G.family.prestable.projection
  let v := b.square.lift a.totalMap (p ≫ u) (by rw [Category.assoc, hu]; exact a.square.w)
  have hv : v ≫ b.totalMap = a.totalMap := b.square.lift_fst _ _ _
  have hw : v ≫ q = p ≫ u := b.square.lift_snd _ _ _
  have P : IsPullback v p q u := by
    have R : IsPullback (v ≫ b.totalMap) p H.family.prestable.projection (u ≫ b.baseMap) := by
      rw [hv, hu]
      exact a.square
    exact R.of_right hw b.square
  have hm (j : Fin n) : F.family.prestable.marks j ≫ v = u ≫ G.family.prestable.marks j := by
    apply b.square.hom_ext
    · rw [Category.assoc, hv, a.marks, Category.assoc, b.marks, ← Category.assoc u, hu]
    · have he : F.family.prestable.marks j ≫ p = 𝟙 _ := F.family.prestable.section_eq j
      have hg : G.family.prestable.marks j ≫ q = 𝟙 _ := G.family.prestable.section_eq j
      rw [Category.assoc, hw, ← Category.assoc, he, Category.id_comp, Category.assoc, hg,
        Category.comp_id]
  have h : u ≫ G.ground = F.ground := by
    rw [← b.ground_eq, ← Category.assoc, hu, a.ground_eq]
  let f : F ⟶ G := ⟨u, v, h, P, hm⟩
  refine ⟨f, ⟨rfl, Arrow.ext hu hv⟩, ?_⟩
  rintro w ⟨h₁, h₂⟩
  apply Arrow.ext h₁
  apply b.square.hom_ext
  · exact (congrArg Arrow.totalMap h₂).trans hv.symm
  · exact w.square.w.trans ((congrArg (p ≫ ·) h₁).trans hw.symm)

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves

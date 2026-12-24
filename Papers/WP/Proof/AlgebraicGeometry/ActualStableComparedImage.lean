import Papers.WP.Proof.AlgebraicGeometry.ActualStableDiagonalSpan

/-! Evaluation of the retained mark under a span of the stabilized curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) {X Y Z : M g 1} {A : M g 0}

private abbrev F := forgetPoint h
private abbrev t := forgetImage h
private abbrev p (B : M g 0) := B.family.prestable.projection

variable (a : A ⟶ (F h).obj X) (b : A ⟶ (F h).obj Y)

private abbrev pullPoint : A.base ⟶ A.family.prestable.curve :=
  a.square.lift (a.baseMap ≫ (t h).app X) (𝟙 A.base) (by
    exact (Category.assoc _ _ _).trans ((congrArg (a.baseMap ≫ ·)
      (forgetImage_section h X)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- First section transported across the comparison to the second family. -/
def comparedImage : A.base ⟶ ((F h).obj Y).family.prestable.curve :=
  pullPoint h a ≫ b.totalMap

theorem comparedImage_over :
    comparedImage h a b ≫ p ((F h).obj Y) = b.baseMap := by
  have hw : pullPoint h a ≫ p A = 𝟙 A.base := a.square.lift_snd _ _ _
  rw [comparedImage, Category.assoc, b.square.w, ← Category.assoc, hw, Category.id_comp]

theorem comparedImage_point (m : (F h).obj Z ⟶ A) (f : Z ⟶ X)
    (hm : m ≫ a = (F h).map f) :
    m.baseMap ≫ comparedImage h a b = (t h).app Z ≫ (m ≫ b).totalMap := by
  have he : m.baseMap ≫ pullPoint h a = (t h).app Z ≫ m.totalMap := by
    apply a.square.hom_ext
    · have ha : pullPoint h a ≫ a.totalMap = a.baseMap ≫ (t h).app X :=
        a.square.lift_fst _ _ _
      rw [Category.assoc, ha, ← Category.assoc, Category.assoc ((t h).app Z)]
      have hb : m.baseMap ≫ a.baseMap = f.baseMap := congrArg Arrow.baseMap hm
      have hc : m.totalMap ≫ a.totalMap = ((F h).map f).totalMap := congrArg Arrow.totalMap hm
      rw [hb, hc]
      exact (t h).naturality f
    · have hs : pullPoint h a ≫ p A = 𝟙 A.base := a.square.lift_snd _ _ _
      rw [Category.assoc, Category.assoc, hs, Category.comp_id, m.square.w, ← Category.assoc]
      exact ((congrArg (· ≫ m.baseMap) (forgetImage_section h Z)).trans
        (Category.id_comp _)).symm
  rw [comparedImage, ← Category.assoc, he, Category.assoc]
  rfl

/-- The given second comparison comes from a marked arrow if and only if
the transported point agrees with the second retained section. -/
theorem comparedImage_iff (m : (F h).obj Z ⟶ A) (f : Z ⟶ X) (hm : m ≫ a = (F h).map f) :
    m.baseMap ≫ comparedImage h a b = m.baseMap ≫ b.baseMap ≫ (t h).app Y ↔
      ∃ k : Z ⟶ Y, (F h).map k = m ≫ b := by
  rw [comparedImage_point h a b m f hm, ← Category.assoc]
  change (t h).app Z ≫ (m ≫ b).totalMap = (m ≫ b).baseMap ≫ (t h).app Y ↔ _
  constructor
  · intro he
    obtain ⟨k, hk⟩ := (retainPoint_map_bijective h (F := Z) (G := Y)).2 ⟨m ≫ b, he⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k, hk⟩
    rw [← hk]
    exact ((t h).naturality k).symm

/-- Retaining the mark is fully faithful, so forgetting it is faithful. -/
theorem forgetPoint_map_injective :
    Function.Injective (fun k : X ⟶ Y => (F h).map k) := by
  intro f k he
  exact (retainPoint_map_bijective h (F := X) (G := Y)).1 (Subtype.ext he)

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

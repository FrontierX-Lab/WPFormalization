import Papers.WP.Proof.AlgebraicGeometry.ActualStableAffineDiagramAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveWithSection

/-! Cartesian properties and descent of arrows for unmarked families with section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

namespace StableCurveWithSection

open StableMarkedFamilyOver

variable {U B : Scheme.{0}} {g : ℕ} {X Y : StableCurveWithSection U g}

/-- A map above a monomorphism of bases is a monomorphism. -/
theorem mono_of_mono (a : X ⟶ Y) [Mono a.val.baseMap] : Mono a := by
  constructor
  intro Z k l he
  have hb : l.val.baseMap = k.val.baseMap := by
    apply (cancel_mono a.val.baseMap).mp
    exact congrArg (fun f : Z ⟶ Y => f.val.baseMap) he.symm
  exact (lift_unique (k ≫ a) a k.val.baseMap rfl).unique ⟨rfl,rfl⟩ ⟨hb,he.symm⟩

/-- Invertibility on the bases detects invertibility of the Cartesian arrow. -/
theorem isIso_of_isIso (a : X ⟶ Y) [IsIso a.val.baseMap] : IsIso a := by
  let _ : Mono a := mono_of_mono a
  obtain ⟨b, ⟨_,hb⟩, _⟩ := lift_unique (𝟙 Y) a (inv a.val.baseMap) (IsIso.inv_hom_id _)
  exact ⟨⟨b, (cancel_mono a).mp (by rw [Category.assoc,hb,Category.comp_id,Category.id_comp]), hb⟩⟩

variable (X) [IsLocallyNoetherian B] (v : B ⟶ X.family.base)

/-- The Cartesian restriction carries the pulled back section through all singular fibres. -/
def pull : StableCurveWithSection U g where
  family := X.family.pull v
  point := pullback.lift (v ≫ X.point) (𝟙 B)
    (by rw [Category.assoc,X.section_eq]
        exact (Category.comp_id v).trans (Category.id_comp v).symm)
  section_eq := pullback.lift_snd _ _ _

/-- The pullback arrow preserves the marked image. -/
def pullMap : X.pull v ⟶ X :=
  ⟨X.family.pullMap v, pullback.lift_fst _ _ _⟩

variable {X} (D : X.family.base.OpenCover) [Category D.I₀] [D.LocallyDirected]
    [∀ i, IsLocallyNoetherian (D.X i)]

/-- Compatible maps of families with section descend over a directed open cover. -/
theorem glue_arrows (y : X.family.base ⟶ Y.family.base) (f : ∀ i : D.I₀, X.pull (D.f i) ⟶ Y)
    (hf : ∀ i, (f i).val.baseMap = D.f i ≫ y)
    (agree : ∀ {i j : D.I₀} (k : X.family.pull (D.f i) ⟶ X.family.pull (D.f j)),
      k ≫ X.family.pullMap (D.f j) = X.family.pullMap (D.f i) → k ≫ (f j).val = (f i).val) :
    ∃ a : X ⟶ Y, a.val.baseMap = y ∧ ∀ i, X.pullMap (D.f i) ≫ a = f i := by
  obtain ⟨a,ha,he⟩ := StableMarkedFamilyOver.glue_arrows D y (fun i => (f i).val) hf agree
  have hm : X.point ≫ a.totalMap = a.baseMap ≫ Y.point := by
    apply Scheme.Cover.hom_ext D
    intro i
    let r := X.pullMap (D.f i)
    have hr : (X.pull (D.f i)).point ≫ r.val.totalMap = D.f i ≫ X.point := r.property
    have hi : r.val.totalMap ≫ a.totalMap = (f i).val.totalMap := congrArg Arrow.totalMap (he i)
    rw [← Category.assoc, ← hr, Category.assoc, hi, (f i).property, hf, Category.assoc, ha]
  exact ⟨⟨a,hm⟩,ha,fun i => Subtype.ext (he i)⟩

end StableCurveWithSection

end WP.AlgebraicGeometry.MarkedCurves

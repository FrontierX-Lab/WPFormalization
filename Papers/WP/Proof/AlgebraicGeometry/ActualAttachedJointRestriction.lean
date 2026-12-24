import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedClosedCrossing

/-! A scheme-theoretic union is detected by simultaneous restriction to its branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

theorem comap_closed (I : W.IdealSheafData) (w : W ⟶ Z) [IsClosedImmersion w] :
    (I.map w).comap w = I := by
  have h : IsPullback I.subschemeι (𝟙 _) w (I.subschemeι ≫ w) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  rw [← ker_subschemeι I, map_ker, ker_pull h]

theorem joint (u : X ⟶ W) (v : Y ⟶ W) (w : W ⟶ Z) [IsClosedImmersion w]
    (e : w.ker = (u ≫ w).ker ⊓ (v ≫ w).ker) : u.ker ⊓ v.ker = ⊥ := by
  have h : (u.ker ⊓ v.ker).map w = (⊥ : W.IdealSheafData).map w := by
    rw [(map_gc w).u_inf, map_ker, map_ker, map_bot, e]
  rw [← comap_closed (u.ker ⊓ v.ker) w, h, comap_closed]

variable [IsClosedImmersion i] [IsClosedImmersion j]

theorem cover (e : i.ker ⊓ j.ker = ⊥) : Set.range i ∪ Set.range j = Set.univ := by
  have hr : (i.ker * j.ker).radical = (i.ker ⊓ j.ker).radical := by
    rw [radical_mul, radical_inf]
  have h : i.ker.support ⊔ j.ker.support = ⊤ := by
    rw [← support_mul, ← support_radical, hr, e, support_radical, support_bot]
  have hi : (i.ker.support : Set Z) = Set.range i := by
    rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  have hj : (j.ker.support : Set Z) = Set.range j := by
    rw [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq]
  rw [← hi, ← hj]
  exact congrArg (fun C : TopologicalSpace.Closeds Z => (C : Set Z)) h

theorem joint_zero (e : i.ker ⊓ j.ker = ⊥) (U : Z.affineOpens)
    (x : Γ(Z, U)) (hx : i.app U x = 0) (hy : j.app U x = 0) : x = 0 := by
  have he : RingHom.ker (i.app U).hom ⊓ RingHom.ker (j.app U).hom = ⊥ := by
    rw [← Scheme.Hom.ker_apply i U, ← Scheme.Hom.ker_apply j U]
    change (i.ker ⊓ j.ker).ideal U = ⊥
    rw [e]
    rfl
  exact (Ideal.mem_bot.mp (he ▸ (show x ∈ RingHom.ker (i.app U).hom ⊓
    RingHom.ker (j.app U).hom from ⟨hx,hy⟩) : x ∈ (⊥ : Ideal Γ(Z, U))))

theorem reduced [IsReduced X] [IsReduced Y] (e : i.ker ⊓ j.ker = ⊥) : IsReduced Z := by
  refine ⟨fun U => ?_⟩
  let r := (i.app U).hom.prod (j.app U).hom
  apply isReduced_of_injective r
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Z.IsSheaf.section_ext
  intro z hz
  obtain ⟨_, ⟨V,hV,rfl⟩,hzV,hVU : V ≤ U⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open hz U.isOpen
  refine ⟨V, hVU, hzV, ?_⟩
  rw [show (Z.presheaf.map (homOfLE hVU).op) 0 = 0 from map_zero
    (Z.presheaf.map (homOfLE hVU).op).hom]
  refine joint_zero e ⟨V,hV⟩ _ ?_ ?_
  · rw [← ConcreteCategory.comp_apply, i.naturality, ConcreteCategory.comp_apply]
    rw [show i.app U x = 0 from congrArg Prod.fst hx]
    simp
  · rw [← ConcreteCategory.comp_apply, j.naturality, ConcreteCategory.comp_apply]
    rw [show j.app U x = 0 from congrArg Prod.snd hx]
    simp

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

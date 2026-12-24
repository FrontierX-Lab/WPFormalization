import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroFixedComponents

/-! Three special points force the identity on each component of a stable rational tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K]
    {q : X ⟶ Spec (CommRingCat.of K)}
    {n : ℕ} {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}

private theorem three_points {A : Type} (S : Set A) (h : 3 ≤ S.encard) :
    ∃ p : Fin 3 → A, Function.Injective p ∧ ∀ i, p i ∈ S := by
  obtain ⟨T, hT, ht⟩ := Set.exists_subset_encard_eq h
  have : Finite ↥T := by
    obtain ⟨x, y, z, _, _, _, he⟩ := Set.encard_eq_three.mp ht
    rw [he]
    exact (Set.finite_singleton z |>.insert y |>.insert x).to_subtype
  let : Fintype ↥T := Fintype.ofFinite _
  have hc : Fintype.card ↥T = 3 := by
    rw [← Nat.card_eq_fintype_card]
    change T.ncard = 3
    rw [Set.ncard_def, ht]
    decide
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
    fun i => hT (e i).property⟩

private theorem line_fix (d : projectiveLine K ≅ projectiveLine K)
    (hd : d.hom ≫ lineStructureMorphism K = lineStructureMorphism K)
    (S : Set ↥(projectiveLine K)) (h : 3 ≤ S.encard)
    (hf : ∀ x ∈ S, d.hom x = x) (hc : ∀ x ∈ S, IsClosed {x}) :
    d.hom = 𝟙 _ := by
  let p := lineStructureMorphism K
  let : Smooth p := originalProjectiveLine_smooth K
  obtain ⟨t, ht, hS⟩ := three_points S h
  let u (i : Fin 3) := pointOfClosedPoint p (t i) (hc _ (hS i))
  have hu (i : Fin 3) : u i ≫ p = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hev (i : Fin 3) : u i (IsLocalRing.closedPoint K) = t i :=
    pointOfClosedPoint_apply _ _ _ _
  have hi : Function.Injective u := by
    intro i j e
    exact ht ((hev i).symm.trans ((congrArg (fun m => m (IsLocalRing.closedPoint K)) e).trans
      (hev j)))
  have hv (i : Fin 3) : u i ≫ d.hom = u i := by
    apply ext_of_apply_closedPoint_eq p _ (hu i)
    · rw [Scheme.Hom.comp_apply, hev, hf _ (hS i)]
    exact (Category.assoc _ _ _).trans ((congrArg (fun v => u i ≫ v) hd).trans (hu i))
  obtain ⟨a, ⟨ha, hm⟩, ha'⟩ := original_projectiveLine_three_point_normalization K u hu hi
  have he : d ≪≫ a = a := by
    apply ha'
    constructor
    · change (d.hom ≫ a.hom) ≫ p = p
      exact (Category.assoc _ _ _).trans ((congrArg (fun v => d.hom ≫ v) ha).trans hd)
    intro i
    change u i ≫ d.hom ≫ a.hom = _
    rw [← Category.assoc, hv, hm]
  apply (cancel_mono a.hom).mp
  rw [Category.id_comp]
  exact congrArg Iso.hom he

omit [IsAlgClosed K] in
private theorem closed_mark (hs : ∀ i, s i ≫ q = 𝟙 _) (x : X) (hx : x ∈ markedSet s) :
    IsClosed {x} := by
  obtain ⟨i, z, rfl⟩ := hx
  have : IsClosedImmersion (s i) := isClosedImmersion_of_comp_eq_id q _ (hs i)
  rw [← Set.image_singleton]
  exact (s i).isClosedMap _ isClosed_singleton

theorem component_fix [IsReduced X] [ConnectedSpace ↥X]
    (h : PrestableFieldFibre q 0) (hs : RationalComponentStable q s)
    (hs' : ∀ i, s i ≫ q = 𝟙 _) (e : MarkedFamilyIso q q s s) (Z : IrreducibleComponent X) :
    ∃ j : projectiveLine K ⟶ X, Set.range j = Z.val ∧ j ≫ e.iso.hom = j := by
  obtain ⟨hmove, hfix⟩ := fixes e.iso hs e.marks h
  obtain ⟨j, hcl, ho, hr, hk⟩ := hs Z.val Z.property
  let : IsReduced (projectiveLine K) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  have hm : e.iso.inv ⁻¹' Z.val = Z.val := congrArg Subtype.val (hmove Z)
  have hr' : Set.range (j ≫ e.iso.hom) = Set.range j := by
    change Set.range (e.iso.hom ∘ j) = _
    rw [Set.range_comp, hr]
    have hi : Function.LeftInverse e.iso.inv e.iso.hom := by
      intro x
      rw [← Scheme.Hom.comp_apply, e.iso.hom_inv_id]
      rfl
    have hr' : Function.RightInverse e.iso.inv e.iso.hom := by
      intro x
      rw [← Scheme.Hom.comp_apply, e.iso.inv_hom_id]
      rfl
    exact (congrFun (Set.image_eq_preimage_of_inverse hi hr') Z.val).trans hm
  obtain ⟨d, hd⟩ := reducedClosedImmersion_exists_lift_of_range_subset
    (j ≫ e.iso.hom) j hr'.le
  let : IsClosedImmersion (d ≫ j) := by rw [hd]; infer_instance
  let : IsClosedImmersion d := IsClosedImmersion.of_comp d j
  let : Surjective d := ⟨by
    intro x
    obtain ⟨y, hy⟩ := hr'.symm ▸ (Set.mem_range_self (f := j) x)
    exact ⟨y, j.injective (by rw [← Scheme.Hom.comp_apply, hd]; exact hy)⟩⟩
  let : IsIso d := isIso_of_isClosedImmersion_of_surjective _
  have hp : d ≫ lineStructureMorphism K = lineStructureMorphism K := by
    rw [← ho, ← Category.assoc, hd, Category.assoc, e.hom_over]
  have hspecial (x : projectiveLine K) (hx : x ∈ componentSpecialSet s Z.val j) :
      e.iso.hom (j x) = j x ∧ IsClosed {j x} := by
    rcases hx with a | ⟨W, hW, hw, hxW⟩
    · exact ⟨fix_mark e.iso e.marks a, closed_mark hs' _ a⟩
    have hb : j x ∈ irreducibleComponentOverlap X :=
      ⟨⟨W, hW⟩, Z, fun v => hw (congrArg Subtype.val v), hxW, hr ▸ Set.mem_range_self x⟩
    exact ⟨hfix _ hb, (actual_prestable_fibre_finite_componentOverlaps h).2.2 _ hb⟩
  have h₁ (x : projectiveLine K) (hx : x ∈ componentSpecialSet s Z.val j) : d x = x := by
    apply j.injective
    rw [← Scheme.Hom.comp_apply, hd]
    exact (hspecial x hx).1
  have h₂ (x : projectiveLine K) (hx : x ∈ componentSpecialSet s Z.val j) : IsClosed {x} := by
    have hc := (hspecial x hx).2.preimage j.continuous
    rwa [← Set.image_singleton, Set.preimage_image_eq _ j.injective] at hc
  have he : d = 𝟙 _ := line_fix (asIso d) hp _ hk h₁ h₂
  exact ⟨j, hr, hd.symm.trans ((congrArg (fun u => u ≫ j) he).trans (Category.id_comp j))⟩

end WP.AlgebraicGeometry.MarkedCurves.RationalTree

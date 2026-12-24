import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineSectionNeighbourhood
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Simultaneous affine restrictions of a genuine marked étale map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

/-- An actual comparison of affine charts carries both original ordered
sections on the same smaller base. -/
structure ActualEtaleCommonAffineMarkedRestriction {B X Y : Scheme.{0}}
    (p : X ⟶ B) (q : Y ⟶ B) (s : B ⟶ X) (t : B ⟶ Y) (f : Y ⟶ X) (x : B) where
  R : CommRingCat
  A : CommRingCat
  C : CommRingCat
  ground : Spec R ⟶ B
  old : Spec A ⟶ X
  new : Spec C ⟶ Y
  oldGround : Spec A ⟶ Spec R
  newGround : Spec C ⟶ Spec R
  oldMark : Spec R ⟶ Spec A
  newMark : Spec R ⟶ Spec C
  comparison : Spec C ⟶ Spec A
  point : Spec R
  groundOpen : IsOpenImmersion ground
  oldOpen : IsOpenImmersion old
  newOpen : IsOpenImmersion new
  comparisonEtale : Etale comparison
  point_eq : ground point = x
  old_over : old ≫ p = oldGround ≫ ground
  new_over : new ≫ q = newGround ≫ ground
  old_section : oldMark ≫ oldGround = 𝟙 _
  new_section : newMark ≫ newGround = 𝟙 _
  old_mark : oldMark ≫ old = ground ≫ s
  new_mark : newMark ≫ new = ground ≫ t
  comparison_over : comparison ≫ oldGround = newGround
  comparison_total : comparison ≫ old = new ≫ f
  comparison_mark : newMark ≫ comparison = oldMark

/-- The actual étale morphism admits an affine comparison at the chosen
marked point, over one genuine affine open of the original coefficient base. -/
theorem actualEtaleCommonAffineMarkedRestriction_exists
    {B X Y : Scheme.{0}} [IsAffine B] (p : X ⟶ B) (q : Y ⟶ B)
    (s : B ⟶ X) (t : B ⟶ Y) (f : Y ⟶ X) [Etale f]
    (hp : s ≫ p = 𝟙 B) (hq : t ≫ q = 𝟙 B) (hOver : f ≫ p = q) (hmark : t ≫ f = s)
    (x : B) : Nonempty (ActualEtaleCommonAffineMarkedRestriction p q s t f x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hsU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (s x)) isOpen_univ
  obtain ⟨R, A, v, a, r, μ, x₀, hv, ha, hx₀, _, hap, hμr, hμa⟩ :=
    actualMarkedAffineSectionNeighbourhood_exists p s hp ⟨U, hU⟩ x hsU
  let : IsOpenImmersion v := hv
  let : IsOpenImmersion a := ha
  have hxA : f (t x) ∈ a.opensRange := by
    rw [show f (t x) = s x from congrArg (fun z : B ⟶ X => z x) hmark]
    refine ⟨μ x₀, ?_⟩
    exact (congrArg (fun z : Spec R ⟶ X => z x₀) hμa).trans (congrArg s hx₀)
  have hxF : t x ∈ f ⁻¹ᵁ a.opensRange := hxA
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, hVa⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxF (f ⁻¹ᵁ a.opensRange).isOpen
  obtain ⟨D, C, w, b, m, τ, x₁, hw, hb, hx₁, hW, hbq, hτm, hτb⟩ :=
    actualMarkedAffineSectionNeighbourhood_exists q t hq ⟨V, hV⟩ x htV
  let : IsOpenImmersion b := hb
  let : IsOpenImmersion w := hw
  have hRange : Set.range (b ≫ f) ⊆ Set.range a := by
    rintro _ ⟨z, rfl⟩
    exact hVa (hW z)
  let j := IsOpenImmersion.lift a (b ≫ f) hRange
  have hja : j ≫ a = b ≫ f := IsOpenImmersion.lift_fac _ _ _
  let : Etale (j ≫ a) := hja.symm ▸ inferInstanceAs (Etale (b ≫ f))
  let : Etale j := Etale.of_comp j a
  have hjOver : (j ≫ r) ≫ v = m ≫ w := by
    rw [Category.assoc, ← hap, ← Category.assoc, hja, Category.assoc, hOver, hbq]
  have hwRange : Set.range w ⊆ Set.range v := by
    rintro _ ⟨z, rfl⟩
    refine ⟨(j ≫ r) (τ z), ?_⟩
    have h := congrArg (fun g : Spec C ⟶ B => g (τ z)) hjOver
    change v ((j ≫ r) (τ z)) = w ((τ ≫ m) z) at h
    rw [hτm] at h
    exact h
  let w₀ := IsOpenImmersion.lift v w hwRange
  have hw₀ : w₀ ≫ v = w := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion w₀ := by
    have : IsOpenImmersion (w₀ ≫ v) := hw₀.symm ▸ hw
    exact IsOpenImmersion.of_comp w₀ v
  have hjr : j ≫ r = m ≫ w₀ := by
    apply (cancel_mono v).mp
    simpa only [Category.assoc, hw₀] using hjOver
  let G := pullback r w₀
  let : IsAffine G := inferInstanceAs (IsAffine (pullback r w₀))
  let e := G.isoSpec
  let old := e.inv ≫ pullback.fst r w₀ ≫ a
  let oldGround := e.inv ≫ pullback.snd r w₀
  let oldMark₀ : Spec D ⟶ G := pullback.lift (w₀ ≫ μ) (𝟙 _) (by
    rw [Category.assoc, hμr, Category.comp_id, Category.id_comp])
  let oldMark := oldMark₀ ≫ e.hom
  let comparison₀ := pullback.lift j m hjr
  let comparison := comparison₀ ≫ e.hom
  let : Etale (comparison₀ ≫ pullback.fst r w₀) :=
    (pullback.lift_fst j m hjr).symm ▸ inferInstanceAs (Etale j)
  let : Etale comparison₀ := Etale.of_comp comparison₀ (pullback.fst r w₀)
  have hMarkJ : τ ≫ j = w₀ ≫ μ := by
    apply (cancel_mono a).mp
    rw [Category.assoc, hja, ← Category.assoc, hτb, Category.assoc, hmark,
      Category.assoc, hμa, ← Category.assoc, hw₀]
  refine ⟨{
    R := D
    A := Γ(G, ⊤)
    C := C
    ground := w
    old := old
    new := b
    oldGround := oldGround
    newGround := m
    oldMark := oldMark
    newMark := τ
    comparison := comparison
    point := x₁
    groundOpen := hw
    oldOpen := inferInstanceAs (IsOpenImmersion (e.inv ≫ pullback.fst r w₀ ≫ a))
    newOpen := hb
    comparisonEtale := inferInstanceAs (Etale (comparison₀ ≫ e.hom))
    point_eq := hx₁
    old_over := ?_
    new_over := hbq
    old_section := ?_
    new_section := hτm
    old_mark := ?_
    new_mark := hτb
    comparison_over := ?_
    comparison_total := ?_
    comparison_mark := ?_ }⟩
  · simp only [old, oldGround, Category.assoc, hap]
    rw [show pullback.fst r w₀ ≫ r ≫ v = pullback.snd r w₀ ≫ w by
      rw [← Category.assoc, pullback.condition, Category.assoc, hw₀]]
  · simp [oldMark, oldGround, oldMark₀]
  · simp only [oldMark, old, Category.assoc, Iso.hom_inv_id_assoc]
    rw [show oldMark₀ ≫ pullback.fst r w₀ ≫ a = (w₀ ≫ μ) ≫ a from
      pullback.lift_fst_assoc _ _ _ _]
    rw [Category.assoc, hμa, ← Category.assoc, hw₀]
  · simp [comparison, oldGround, comparison₀]
  · simp [comparison, old, comparison₀, hja]
  · change τ ≫ comparison₀ ≫ e.hom = oldMark₀ ≫ e.hom
    have h : τ ≫ comparison₀ = oldMark₀ := by
      apply pullback.hom_ext
      · simp [comparison₀, oldMark₀, hMarkJ]
      · simp [comparison₀, oldMark₀, hτm]
    rw [← Category.assoc, h]

end WP.AlgebraicGeometry

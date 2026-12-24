import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOriginalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineFiniteBoundary

/-! The three original sections on every field fibre of the initial projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open RelativeP1 NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open Generic IsLocalRing

variable [Algebra ℂ R] {I : Type} (ρ : ℂ[X] →+* R) (x : I → R)
    {K : Type} [Field K] [IsAlgClosed K]

local notation "q" => RelativeP1.toBase ℂ R ρ
local notation "k₀" => Spec (CommRingCat.of K)

omit [Algebra ℂ R] [IsAlgClosed K] in
theorem initial_label (y : k₀ ⟶ B)
    (s : Option I → (k₀ ⟶ pullback (q) y))
    (hs : ∀ i, s i ≫ pullback.fst (q) y = y ≫ points R ρ x i)
    (hs' : ∀ i, s i ≫ pullback.snd (q) y = 𝟙 _) :
    ∃ E : pullback (q) y ≅ projectiveLine K,
      ∀ i, s i ≫ E.hom = labelled ((Spec.preimage y).hom ∘ x) i := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective y
  let f := φ.hom
  let h := line_square ρ f
  let E := h.isoPullback.symm ≪≫ absolute (f.comp ρ)
  refine ⟨E, fun i => ?_⟩
  have e : points K (f.comp ρ) (f ∘ x) i ≫ h.isoPullback.hom = s i := by
    apply pullback.hom_ext
    · rw [Category.assoc, h.isoPullback_hom_fst]
      exact (points_change (ρ := ρ) (x := x) f i).trans (hs i).symm
    · rw [Category.assoc, h.isoPullback_hom_snd]
      exact (points_chart K _ _ i).some.section_eq.trans (hs' i).symm
  rw [← e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, absolute_points,
    Spec.preimage_map]

omit [Algebra ℂ R] [IsAlgClosed K] in
theorem initial_three (h01 : ∃ i j, x i = 0 ∧ x j = 1) (y : k₀ ⟶ B)
    (s : Option I → (k₀ ⟶ pullback (q) y))
    (hs : ∀ i, s i ≫ pullback.fst (q) y = y ≫ points R ρ x i)
    (hs' : ∀ i, s i ≫ pullback.snd (q) y = 𝟙 _) :
    ∀ Z ∈ irreducibleComponents ↥(pullback (q) y),
      ∃ a : Fin 3 → ↥(pullback (q) y), Function.Injective a ∧
        ∀ i, a i ∈ Z ∧ ((∃ j, s j (closedPoint K) = a i) ∨
          ∃ W ∈ irreducibleComponents ↥(pullback (q) y), W ≠ Z ∧ a i ∈ W) := by
  obtain ⟨i,j,hi,hj⟩ := h01
  obtain ⟨E,hE⟩ := initial_label ρ x y s hs hs'
  let b : Fin 3 → Option I := ![some i, some j, none]
  have hb (l : Fin 3) : s (b l) ≫ E.hom = specialPoint K l := by
    rw [hE]
    fin_cases l
    · change affinePoint K ((Spec.preimage y).hom (x i)) = _
      rw [hi,map_zero]
      rfl
    · change affinePoint K ((Spec.preimage y).hom (x j)) = _
      rw [hj,map_one]
      rfl
    · rfl
  let _ := ProjectiveLineGeometry.projectiveLine_irreducible K
  let _ : IrreducibleSpace ↥(pullback (q) y) :=
    Function.Surjective.irreducibleSpace E.inv.continuous E.inv.homeomorph.surjective
  intro Z hZ
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ
  subst Z
  refine ⟨fun l => s (b l) (closedPoint K), ?_, fun l => ⟨trivial, Or.inl ⟨b l,rfl⟩⟩⟩
  intro a c he
  by_contra hn
  have hh : specialPoint K a (closedPoint K) = specialPoint K c (closedPoint K) := by
    rw [← hb, ← hb]
    exact congrArg E.hom he
  exact Set.disjoint_left.mp (specialPoints_pairwise_disjoint K hn)
    ⟨_,hh⟩ ⟨_,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree

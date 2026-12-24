import Papers.WP.Proof.AlgebraicGeometry.ActualNativeStructureH1AffineFlatChange

/-! Refinement of an affine cover preserves the native connecting class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

variable {X : Scheme.{u}} {n m : ℕ}
  (S : ShortComplex (AdditiveSheaves X)) (U : Fin n → X.Opens)

private abbrev cClass :
    openCoverOneCocycles S.X₁ U →+ OpenCoverCechH1 S.X₁ U :=
  QuotientAddGroup.mk' (openCoverZeroDifferential S.X₁ U).range

private def LocalWitness
    (q : S.X₃.obj.obj (op ⊤)) (c : openCoverOneCocycles S.X₁ U) : Prop :=
  ∃ s : ∀ j, S.X₂.obj.obj (op (U j)),
    (∀ j, S.g.hom.app (op (U j)) (s j) = abRes S.X₃ le_top q) ∧
    ∀ j k (W : X.Opens) (hj : W ≤ U j) (hk : W ≤ U k),
      abRes S.X₂ hj (s j) - abRes S.X₂ hk (s k) =
        S.f.hom.app (op W) (abRes S.X₁ (le_inf hj hk) (c.val j k))

private theorem selected {A B : Type*} (f : A → B) {P : A → Prop} {h : ∃ a, P a}
    {Q : A → Prop} (he : ∀ a, P a → Q a) :
    ∃ a, Q a ∧ f a = f h.choose := ⟨h.choose,he _ h.choose_spec,rfl⟩

private theorem chosen (hS : S.ShortExact)
    (l : ∀ j, Function.Surjective (S.g.hom.app (op (U j))))
    (q : S.X₃.obj.obj (op ⊤)) :
    ∃ c, LocalWitness S U q c ∧
      cClass S U c = topSectionsToOpenCoverCechH1 S U hS l q := by
  apply selected (cClass S U)
  exact fun _ h => h

private theorem abRes_self {F : AdditiveSheaves X} {W : X.Opens}
    (a : F.obj.obj (op W)) : abRes F (le_refl W) a = a := by
  change (F.obj.map (homOfLE (le_refl W)).op) a = a
  have h : F.obj.map (homOfLE (le_refl W)).op = 𝟙 (F.obj.obj (op W)) := by
    rw [show (homOfLE (le_refl W)).op = 𝟙 (op W) from Subsingleton.elim _ _,
      F.obj.map_id]
  exact congrArg (fun f => f a) h

private theorem localLifts_cocycle_class_eq (hS : S.ShortExact)
    {q : S.X₃.obj.obj (op ⊤)} {c d : openCoverOneCocycles S.X₁ U}
    (hc : LocalWitness S U q c) (hd : LocalWitness S U q d) :
    cClass S U c = cClass S U d := by
  classical
  have : Mono S.f := hS.mono_f
  obtain ⟨s,hs,hsd⟩ := hc
  obtain ⟨t,ht,htd⟩ := hd
  have hz (j : Fin n) : S.g.hom.app (op (U j)) (s j - t j) = 0 := by
    rw [map_sub, hs, ht, sub_self]
  choose a ha using fun j => exists_kernel_section S hS (U j) _ (hz j)
  have hex : openCoverZeroDifferential S.X₁ U a = c - d := by
    apply Subtype.ext
    funext j k
    let W := U j ⊓ U k
    apply app_injective S.f W
    change S.f.hom.app (op W) (abRes S.X₁ inf_le_left (a j) - abRes S.X₁ inf_le_right (a k)) =
      S.f.hom.app (op W) (c.val j k - d.val j k)
    have hc' := hsd j k W inf_le_left inf_le_right
    have hd' := htd j k W inf_le_left inf_le_right
    rw [abRes_self] at hc' hd'
    have hMap (m : Fin n) (hm : W ≤ U m) :
        S.f.hom.app (op W) (abRes S.X₁ hm (a m)) =
          abRes S.X₂ hm (s m) - abRes S.X₂ hm (t m) := by
      rw [app_abRes, ha m, map_sub]
    rw [map_sub, map_sub, hMap j inf_le_left, hMap k inf_le_right, ← hc', ← hd']
    abel
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff (c - d)).mpr ⟨a,hex⟩
variable (V : Fin m → X.Opens) (r : Fin m → Fin n) (h : ∀ i, V i ≤ U (r i))

/-- Restriction of a Čech cocycle along a specified refinement. -/
def restrictCocycle (F : AdditiveSheaves X) (c : openCoverOneCocycles F U) :
    openCoverOneCocycles F V :=
  ⟨fun i j => abRes F (inf_le_inf (h i) (h j)) (c.val (r i) (r j)), by
    intro i j k W hi hj hk
    simp only [abRes_abRes]
    exact c.property (r i) (r j) (r k) W (hi.trans (h i)) (hj.trans (h j)) (hk.trans (h k))⟩

variable [HasExt.{u} (AdditiveSheaves X)]

private theorem witness_read [Injective S.X₂] (hS : S.ShortExact)
    (l : ∀ j, Function.Surjective (S.g.hom.app (op (U j)))) (hu : iSup U = ⊤)
    (q : S.X₃.obj.obj (op ⊤)) (c : openCoverOneCocycles S.X₁ U)
    (hc : LocalWitness S U q c) :
    openCoverCechH1AddEquivNativeH1 S U hS l hu (cClass S U c) =
      topSectionConnecting S hS q := by
  obtain ⟨d,hd,he⟩ := chosen S U hS l q
  rw [localLifts_cocycle_class_eq S U hS hc hd, he]
  exact openCoverCechH1AddEquivNativeH1_connecting U hS l hu q

theorem read_refinement [Injective S.X₂] (hS : S.ShortExact)
    (l : ∀ j, Function.Surjective (S.g.hom.app (op (U j)))) (hu : iSup U = ⊤)
    (k : ∀ j, Function.Surjective (S.g.hom.app (op (V j)))) (hv : iSup V = ⊤)
    (c : openCoverOneCocycles S.X₁ U) :
    openCoverCechH1AddEquivNativeH1 S V hS k hv
      (QuotientAddGroup.mk (restrictCocycle U V r h S.X₁ c)) =
    openCoverCechH1AddEquivNativeH1 S U hS l hu (QuotientAddGroup.mk c) := by
  let _ : TopCat.Sheaf.IsFlasque S.X₂ := additive_sheaf_isFlasque_of_injective S.X₂
  obtain ⟨q,s,hs,hc⟩ := exists_quotient_section_representing_open_cover_cocycle
    S.f S.g S.zero U hu c.val c.property
  refine Eq.trans (witness_read S V hS k hv q _ ?_)
    (witness_read S U hS l hu q c ⟨s,hs,hc⟩).symm
  refine ⟨fun i => abRes S.X₂ (h i) (s (r i)), ?_, ?_⟩
  · intro i
    rw [app_abRes, hs, abRes_abRes]
  · intro i j W hi hj
    simp only [restrictCocycle, abRes_abRes]
    exact hc (r i) (r j) W (hi.trans (h i)) (hj.trans (h j))

end WP.AlgebraicGeometry.MarkedCurves.Hodge
